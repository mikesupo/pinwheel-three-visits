import Assembly
/- Claude, Return 003, 30 December 2026. From a suffix record to every tuple it covers, and a
   tree checker whose acceptance proves coverage. Lean 4.19.0, no compiled decisions. -/
namespace Three

def at_ (l : List Int) (i : Nat) : Int := l.getD i 0

/-- Admissible clipped columns for width q. -/
structure Adm (q : Nat) (B : List Int) : Prop where
  len : B.length = q
  inc : ∀ i, i + 1 < q → at_ B i < at_ B (i+1)
  lo : ∀ i, i < q → 1 - (q : Int) ≤ at_ B i
  hi : ∀ i, i < q → at_ B i ≤ (i : Int)

/-- The original local test of Seven Units section 2 at one pair (B, A). The bound 2 ≤ t is part of
    it: the paper takes t = max {2, moved releases}, and outsiders with release 2 rely on it. -/
def Passes (q : Nat) (B A : List Int) : Prop :=
  ∃ (Y : List Int) (t : Int),
    (Y.length = q ∧ Y.Nodup ∧ ∀ i, i < q → 1 ≤ at_ Y i ∧ at_ Y i ≤ (q : Int)) ∧
    (∀ i, i < q → at_ B i ≤ at_ Y i) ∧
    (∀ i, i < q → at_ B i < at_ Y i → at_ Y i + at_ B i - at_ A i ≤ t) ∧
    2 ≤ t ∧
    Counts (List.range q) (fun i => at_ Y i + at_ B i - at_ A i) t

/-- The finite check of one record: k leading coordinates free, H the top of the family. -/
def leafOK (q k : Nat) (A H Y : List Int) (t : Int) : Bool :=
  decide (Y.length = q) && decide Y.Nodup && decide (2 ≤ t) &&
  (List.range q).all (fun i =>
    decide (1 ≤ at_ Y i) && decide (at_ Y i ≤ (q : Int)) && decide (at_ H i ≤ at_ Y i) &&
    (!decide (at_ H i < at_ Y i) || decide (at_ Y i + at_ H i - at_ A i ≤ t)) &&
    (!(decide (i < k) && decide (at_ H i = at_ Y i)) || decide (at_ Y i + at_ H i - at_ A i - 1 ≤ t))) &&
  (List.range t.toNat).all (fun j =>
    decide (j = 0) || decide (j ≤ (List.range q).countP (fun i => decide (at_ Y i + at_ H i - at_ A i ≤ (j : Int)))))

/-- A record covers every B below H that agrees with H from coordinate k on. -/
theorem leaf_sound {q k : Nat} {A H Y B : List Int} {t : Int} (h : leafOK q k A H Y t = true)
    (le : ∀ i, i < q → at_ B i ≤ at_ H i) (fixed : ∀ i, i < q → k ≤ i → at_ B i = at_ H i) :
    Passes q B A := by
  unfold leafOK at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, Bool.and_eq_false_iff] at h
  obtain ⟨⟨⟨⟨hlen, hnd⟩, ht2⟩, hc⟩, hj⟩ := h
  have cert : Counts (List.range q) (fun i => at_ Y i + at_ H i - at_ A i) t := by
    intro j h1 h2
    rcases hj j (by omega) with h0 | hh
    · omega
    · exact hh
  have env := envelope (G := List.range q) (b := at_ B) (B := at_ B) (H := at_ H) (A := at_ A)
    (y := at_ Y) (t := t) (free := fun i => i < k)
    (fun i hi => le i (List.mem_range.mp hi))
    (fun i hi hlt => by
      have hq := List.mem_range.mp hi
      apply Classical.byContradiction
      intro hk
      have := fixed i hq (by omega)
      omega)
    (fun i hi => (hc i (List.mem_range.mp hi)).1.1.2)
    (fun _ _ h => h)
    (fun i hi hlt => by
      rcases (hc i (List.mem_range.mp hi)).1.2 with h | h
      · exact absurd hlt h
      · exact h)
    (fun i hi hk he => by
      rcases (hc i (List.mem_range.mp hi)).2 with (h | h) | h
      · exact absurd hk h
      · exact absurd he h
      · exact h)
    cert
  refine ⟨Y, t, ⟨hlen, hnd, fun i hi => ⟨(hc i hi).1.1.1.1, (hc i hi).1.1.1.2⟩⟩, ?_, ?_, ht2, env.2⟩
  · intro i hi
    have := le i hi
    have := (hc i hi).1.1.2
    omega
  · intro i hi h
    exact env.1 i (List.mem_range.mpr hi) h

inductive Tree where
  | leaf (t : Int) (Y : List Int)
  | node (kids : List Tree)

def top (q : Nat) : List Int → Int
  | [] => (q : Int) - 1
  | x :: _ => x - 1

/-- Fill the k free coordinates as high as strict increase permits. -/
def fill (q k : Nat) (suf : List Int) : List Int :=
  (List.range k).map (fun i => top q suf - ((k - 1 - i : Nat) : Int)) ++ suf

mutual
def check (q : Nat) (A : List Int) : Nat → List Int → Tree → Bool
  | k, suf, .leaf t Y => leafOK q k A (fill q k suf) Y t
  | 0, _, .node _ => false
  | k+1, suf, .node kids =>
      checkKids q A k suf ((k : Int) + 1 - (q : Int)) (top q suf) kids
def checkKids (q : Nat) (A : List Int) (k : Nat) (suf : List Int) (x hi : Int) : List Tree → Bool
  | [] => decide (hi < x)
  | c :: cs => check q A k (x :: suf) c && checkKids q A k suf (x+1) hi cs
end

theorem at_fill_low {q k i : Nat} (suf : List Int) (h : i < k) :
    at_ (fill q k suf) i = top q suf - ((k - 1 - i : Nat) : Int) := by
  unfold at_ fill
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simpa using h)]
  simp [h]

theorem at_fill_high {q k i : Nat} (suf : List Int) (h : k ≤ i) :
    at_ (fill q k suf) i = at_ suf (i - k) := by
  unfold at_ fill
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by simpa using h)]
  simp

theorem at_drop (B : List Int) (k i : Nat) : at_ (B.drop k) i = at_ B (k+i) := by
  unfold at_
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_drop]

theorem gapInc {q : Nat} {B : List Int} (a : Adm q B) (i d : Nat) (h : i + d < q) :
    at_ B i + (d : Int) ≤ at_ B (i+d) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have := ih (by omega)
    have h2 := a.inc (i+d) (by omega)
    rw [show i + (d+1) = i + d + 1 by omega]
    omega

theorem below_top {q k : Nat} {B : List Int} (a : Adm q B) (hk : k ≤ q) {i : Nat} (hi : i < k) :
    at_ B i + ((k - 1 - i : Nat) : Int) ≤ top q (B.drop k) := by
  have g := gapInc a i (k - 1 - i) (by omega)
  have e : i + (k - 1 - i) = k - 1 := by omega
  rw [e] at g
  have : at_ B (k-1) ≤ top q (B.drop k) := by
    cases hd : B.drop k with
    | nil =>
      have : q ≤ k := by
        have := congrArg List.length hd
        rw [List.length_drop, a.len] at this
        simp at this; omega
      have := a.hi (k-1) (by omega)
      simp only [top]; omega
    | cons x xs =>
      have hkq : k < q := by
        have := congrArg List.length hd
        rw [List.length_drop, a.len] at this
        simp at this; omega
      have hx : x = at_ B k := by
        have := at_drop B k 0
        rw [hd] at this
        simpa [at_] using this
      have := a.inc (k-1) (by omega)
      rw [show k - 1 + 1 = k by omega] at this
      simp only [top]; omega
  omega

/-- Acceptance by the checker proves the local test for every admissible B under the node. -/
theorem check_sound (q : Nat) (A : List Int) :
    ∀ (tree : Tree) (k : Nat) (suf : List Int), k ≤ q → check q A k suf tree = true →
      ∀ B, Adm q B → B.drop k = suf → Passes q B A := by
  intro tree
  induction tree using Tree.rec
    (motive_2 := fun kids => ∀ (k : Nat) (suf : List Int) (x hi : Int), k < q →
      checkKids q A k suf x hi kids = true →
      ∀ B, Adm q B → B.drop (k+1) = suf → x ≤ at_ B k → at_ B k ≤ hi → Passes q B A) with
  | leaf t Y =>
    intro k suf hk h B a hs
    rw [check] at h
    refine leaf_sound h ?_ ?_
    · intro i hi
      by_cases hik : i < k
      · rw [at_fill_low suf hik]
        have := below_top a hk hik
        rw [hs] at this
        omega
      · rw [at_fill_high suf (by omega), ← hs, at_drop]
        rw [show k + (i - k) = i by omega]
        omega
    · intro i hi hik
      rw [at_fill_high suf hik, ← hs, at_drop]
      rw [show k + (i - k) = i by omega]
  | node kids ih =>
    intro k suf hk h B a hs
    cases k with
    | zero => simp [check] at h
    | succ k =>
      unfold check at h
      refine ih k suf _ _ (by omega) h B a hs ?_ ?_
      · have h0 := a.lo 0 (by omega)
        have g := gapInc a 0 k (by omega)
        rw [Nat.zero_add] at g
        omega
      · have := below_top a hk (show k < k+1 by omega)
        rw [hs] at this
        simpa using this
  | nil =>
    rename_i k suf x hi hk h B a hs h1 h2
    simp [checkKids] at h
    omega
  | cons c cs ihc ihcs =>
    rename_i k suf x hi hk h B a hs h1 h2
    unfold checkKids at h
    rw [Bool.and_eq_true] at h
    by_cases hx : at_ B k = x
    · refine ihc k (x :: suf) (by omega) h.1 B a ?_
      have hkq : k < q := hk
      rw [List.drop_eq_getElem_cons (by rw [a.len]; exact hkq), hs]
      congr 1
      rw [← hx]
      unfold at_
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [a.len]; exact hkq)]
      rfl
    · exact ihcs k suf (x+1) hi hk h.2 B a hs (by omega) h2

def inserts (x : Nat) : List Nat → List (List Nat)
  | [] => [[x]]
  | y :: ys => (x :: y :: ys) :: (inserts x ys).map (y :: ·)

def perms : List Nat → List (List Nat)
  | [] => [[]]
  | x :: xs => (perms xs).flatMap (inserts x)

theorem mem_inserts (x : Nat) (s t : List Nat) : s ++ x :: t ∈ inserts x (s ++ t) := by
  induction s with
  | nil => cases t <;> simp [inserts]
  | cons y ys ih =>
    simp only [List.cons_append, inserts, List.mem_cons, List.mem_map]
    exact Or.inr ⟨_, ih, rfl⟩

/-- Every rearrangement is listed. -/
theorem mem_perms (l : List Nat) : ∀ a : List Nat, a.Perm l → a ∈ perms l := by
  induction l with
  | nil => intro a h; simp [perms, h.eq_nil]
  | cons x xs ih =>
    intro a h
    obtain ⟨s, t, rfl⟩ := List.append_of_mem (h.mem_iff.mpr (List.mem_cons_self ..))
    have : (s ++ t).Perm xs := (List.perm_middle.symm.trans h).cons_inv
    simp only [perms, List.mem_flatMap]
    exact ⟨_, ih _ this, mem_inserts x s t⟩

def orders (q : Nat) : List Nat := (List.range q).map (· + 1)

def cast (a : List Nat) : List Int := a.map Int.ofNat

/-- A table lists one tree per order of 1..q, in the order of `perms`. -/
def tableOK (q : Nat) (table : List (List Nat × Tree)) : Bool :=
  decide (table.map Prod.fst = perms (orders q)) &&
  table.all (fun p => check q (cast p.1) q [] p.2)

theorem table_sound {q : Nat} {table : List (List Nat × Tree)} (h : tableOK q table = true) :
    ∀ a : List Nat, a.Perm (orders q) → ∀ B, Adm q B → Passes q B (cast a) := by
  intro a ha B hB
  unfold tableOK at h
  rw [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  have := mem_perms _ a ha
  rw [← h.1] at this
  obtain ⟨p, hp, e⟩ := List.mem_map.mp this
  have hc := h.2 p hp
  rw [e] at hc
  exact check_sound q (cast a) p.2 q [] (Nat.le_refl _) hc B hB
    (by rw [List.drop_eq_nil_of_le (by rw [hB.len]; omega)])

#print axioms leaf_sound
#print axioms check_sound
#print axioms table_sound
end Three
