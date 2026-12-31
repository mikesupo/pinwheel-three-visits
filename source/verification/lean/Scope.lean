import Boundary
import Example9
import PivotBound
/- Claude, Return 005, 30 December 2026. Attempts to break the statement of Claim B, and what the
   nine-task witness shows. Lean 4.19.0, no compiled decisions. -/
namespace Three
variable {T : Type} [DecidableEq T] {w s : List T} {f : T → Int}

/- 1. Claim B again, written from the note without spots, visit, rankOf or Window. -/

/-- Three occurrences of each task in 3n slots; consecutive occurrences at least f apart. -/
def NoteWord (w s : List T) (f : T → Int) : Prop :=
  s.Nodup ∧ w.length = 3 * s.length ∧ (∀ i ∈ s, w.count i = 3) ∧
  ∀ i ∈ s, ∀ p q : Nat, p < q → w[p]? = some i → w[q]? = some i →
    (∀ k, p < k → k < q → w[k]? ≠ some i) → (p : Int) + f i ≤ q

theorem length_spots (w : List T) (i : T) : (spots w i).length = w.count i := by
  induction w with
  | nil => rfl
  | cons a l ih =>
    rw [show a :: l = [a] ++ l from rfl, spots_append, List.length_append, List.length_map, ih,
      List.count_append]
    congr 1
    by_cases h : a = i
    · subst h; simp [spots, List.range_succ]
    · simp [spots, List.range_succ, h]

theorem in_spots {i : T} {k : Nat} : k ∈ spots w i ↔ w[k]? = some i := by
  unfold spots
  rw [List.mem_filter, List.mem_range, decide_eq_true_eq]
  exact ⟨fun h => h.2, fun h => ⟨(List.getElem?_eq_some_iff.mp h).1, h⟩⟩

theorem three_spots {i : T} (c : w.count i = 3) :
    ∃ p q r, spots w i = [p, q, r] ∧ p < q ∧ q < r := by
  have len : (spots w i).length = 3 := by rw [length_spots]; exact c
  match e : spots w i, len with
  | [p, q, r], _ =>
    have pw : (spots w i).Pairwise (· < ·) := List.Pairwise.filter _ List.pairwise_lt_range
    rw [e] at pw
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil] at pw
    exact ⟨p, q, r, rfl, pw.1 q (Or.inl rfl), pw.2.1 r (Or.inl rfl)⟩

theorem note_iff : NoteWord w s f ↔ Feasible w s f := by
  constructor
  · rintro ⟨nd, len, cnt, gap⟩
    refine ⟨nd, len, fun i hi => ?_⟩
    obtain ⟨p, q, r, e, pq, qr⟩ := three_spots (cnt i hi)
    have at_ : ∀ k, k ∈ [p, q, r] → w[k]? = some i := fun k hk => in_spots.mp (e ▸ hk)
    have only : ∀ k, w[k]? = some i → k = p ∨ k = q ∨ k = r := fun k hk => by
      have : k ∈ spots w i := in_spots.mpr hk
      rw [e] at this
      simpa using this
    refine ⟨p, q, r, e, ?_, ?_⟩
    · refine gap i hi p q pq (at_ p (by simp)) (at_ q (by simp)) (fun k a b hk => ?_)
      have := only k hk; omega
    · refine gap i hi q r qr (at_ q (by simp)) (at_ r (by simp)) (fun k a b hk => ?_)
      have := only k hk; omega
  · rintro ⟨nd, len, three⟩
    refine ⟨nd, len, fun i hi => ?_, fun i hi p q pq hp hq between => ?_⟩
    · obtain ⟨p, q, r, e, _⟩ := three i hi
      rw [← length_spots, e]; rfl
    obtain ⟨a, b, c, e, g1, g2⟩ := three i hi
    have pw : (spots w i).Pairwise (· < ·) := List.Pairwise.filter _ List.pairwise_lt_range
    rw [e] at pw
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil] at pw
    have ab : a < b := pw.1 b (Or.inl rfl)
    have bc : b < c := pw.2.1 c (Or.inl rfl)
    have mp : p ∈ spots w i := in_spots.mpr hp
    have mq : q ∈ spots w i := in_spots.mpr hq
    rw [e] at mp mq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mp mq
    have na : ∀ k, k ∈ [a, b, c] → ¬ (p < k ∧ k < q) := fun k hk ⟨u, v⟩ =>
      between k u v (in_spots.mp (e ▸ hk))
    have := na b (by simp)
    rcases mp with rfl | rfl | rfl <;> rcases mq with rfl | rfl | rfl <;> omega

/-- p holds the second occurrence of i. -/
def Second (w : List T) (i : T) (p : Nat) : Prop := w[p]? = some i ∧ (w.take p).count i = 1

theorem second_is_visit {i : T} {m : Nat} (c : w.count i = 3) (h : Second w i m) :
    visit w 1 i = (m : Int) + 1 := by
  obtain ⟨p, q, r, e, pq, qr⟩ := three_spots c
  have mem : m ∈ spots w i := in_spots.mpr h.1
  have before : (w.take m).count i = (spots w i).countP (fun k => decide (k < m)) := by
    have mlt : m < w.length := (List.getElem?_eq_some_iff.mp h.1).1
    have split : spots w i = spots (w.take m) i ++ (spots (w.drop m) i).map (m + ·) := by
      have := spots_append (w.take m) (w.drop m) i
      rw [List.take_append_drop, List.length_take, Nat.min_eq_left (Nat.le_of_lt mlt)] at this
      exact this
    rw [split, List.countP_append, ← length_spots]
    have low : (spots (w.take m) i).countP (fun k => decide (k < m)) = (spots (w.take m) i).length :=
      List.countP_eq_length.mpr (fun k hk => by
        have := (mem_spots hk).1
        rw [List.length_take] at this
        simp; omega)
    have high : ((spots (w.drop m) i).map (m + ·)).countP (fun k => decide (k < m)) = 0 :=
      List.countP_eq_zero.mpr (fun k hk => by
        obtain ⟨j, _, rfl⟩ := List.mem_map.mp hk
        simp)
    omega
  have one := h.2
  rw [before, e] at one
  rw [e] at mem
  have mq : m = q := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl
    · simp [List.countP_cons, show ¬ q < m by omega, show ¬ r < m by omega] at one
    · rfl
    · simp [List.countP_cons, show p < m by omega, show q < m by omega] at one
  simp [visit, e, mq]

omit [DecidableEq T] in
theorem countP_positions (p : T → Bool) (t : List T) :
    t.countP p = (List.range t.length).countP (fun k => t[k]?.any p) := by
  induction t with
  | nil => rfl
  | cons a l ih =>
    rw [List.length_cons, List.range_succ_eq_map, List.countP_cons, List.countP_cons,
      List.countP_map, ih]
    have : (List.range l.length).countP ((fun k => (a :: l)[k]?.any p) ∘ Nat.succ)
        = (List.range l.length).countP (fun k => l[k]?.any p) := by
      apply List.countP_congr
      intro k _
      simp
    rw [this]
    simp

/-- Claim B as the note words it. b = (second slot, from 1) - n; rank = place k in the order, from 1. -/
theorem claimB_note (h : NoteWord w s f) (t : List T) (pt : t.Perm s) (slot : T → Nat)
    (second : ∀ i ∈ s, Second w i (slot i))
    (sorted : t.Pairwise (fun a b => slot a < slot b))
    (below : (List.range t.length).countP (fun (k : Nat) => t[k]?.any (fun i =>
        decide ((slot i : Int) + 1 - s.length < (k : Int) + 1))) ≤ 7)
    (above : (List.range t.length).countP (fun (k : Nat) => t[k]?.any (fun i =>
        decide ((k : Int) + 1 < (slot i : Int) + 1 - s.length))) ≤ 7) :
    ∃ w', NoteWord w' s f ∧ ∃ x y z : List T, x.Perm s ∧ y.Perm s ∧ z.Perm s ∧ w' = x ++ y ++ z := by
  have feas := note_iff.mp h
  have vis : ∀ i ∈ s, visit w 1 i = (slot i : Int) + 1 := fun i hi =>
    second_is_visit (h.2.2.1 i hi) (second i hi)
  have mem : ∀ i ∈ t, i ∈ s := fun i hi => pt.mem_iff.mp hi
  have inc : t.Pairwise (fun a b => visit w 1 a < visit w 1 b) :=
    sorted.imp_of_mem (fun ha hb l => by rw [vis _ (mem _ ha), vis _ (mem _ hb)]; omega)
  have rank : ∀ k (hk : k < t.length), rankOf s (visit w 1) t[k] = (k : Int) + 1 := fun k hk => by
    unfold rankOf
    rw [← pt.countP_eq, countBelow inc k hk]; omega
  have same : ∀ (P : Int → Int → Bool),
      s.countP (fun i => P (visit w 1 i - (s.length : Int)) (rankOf s (visit w 1) i)) =
      (List.range t.length).countP (fun (k : Nat) => t[k]?.any (fun i =>
        P ((slot i : Int) + 1 - s.length) ((k : Int) + 1))) := by
    intro P
    rw [← pt.countP_eq, countP_positions]
    apply List.countP_congr
    intro k hk
    have hk' := List.mem_range.mp hk
    simp only [List.getElem?_eq_getElem hk', Option.any_some]
    rw [rank k hk', vis _ (mem _ (List.getElem_mem hk'))]
  have win : Window w s 7 :=
    ⟨by rw [same (fun b r => decide (b < r))]; exact below,
     by rw [same (fun b r => decide (r < b))]; exact above⟩
  obtain ⟨w', fw, x, y, z, px, py, pz, e⟩ := claimB7 feas win
  exact ⟨w', note_iff.mpr fw, x, y, z, px, py, pz, e⟩

/-- The order and the second slots the note speaks of always exist, so the statement is not empty. -/
theorem note_order_exists (h : NoteWord w s f) :
    ∃ t : List T, ∃ slot : T → Nat, t.Perm s ∧ (∀ i ∈ s, Second w i (slot i)) ∧
      t.Pairwise (fun a b => slot a < slot b) := by
  have feas := note_iff.mp h
  have times := times_of feas
  obtain ⟨t, p, inc⟩ := ascending times.2.1
  refine ⟨t, fun i => (spots w i).getD 1 0, p, fun i hi => ?_, ?_⟩
  · obtain ⟨a, b, c, e, ab, bc⟩ := three_spots (h.2.2.1 i hi)
    have hb : w[b]? = some i := in_spots.mp (by rw [e]; simp)
    refine ⟨by simpa [e] using hb, ?_⟩
    have mlt : b < w.length := (List.getElem?_eq_some_iff.mp hb).1
    have split := spots_append (w.take b) (w.drop b) i
    rw [List.take_append_drop, List.length_take, Nat.min_eq_left (Nat.le_of_lt mlt)] at split
    have low : (spots (w.take b) i).countP (fun k => decide (k < b)) = (spots (w.take b) i).length :=
      List.countP_eq_length.mpr (fun k hk => by
        have := (mem_spots hk).1
        rw [List.length_take] at this
        simp; omega)
    have high : ((spots (w.drop b) i).map (b + ·)).countP (fun k => decide (k < b)) = 0 :=
      List.countP_eq_zero.mpr (fun k hk => by
        obtain ⟨j, _, rfl⟩ := List.mem_map.mp hk
        simp)
    have all : (spots w i).countP (fun k => decide (k < b)) = 1 := by
      rw [e]; simp [List.countP_cons, ab, show ¬ c < b by omega]
    rw [split, List.countP_append, low, high] at all
    show (w.take ((spots w i).getD 1 0)).count i = 1
    rw [e]
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    rw [← length_spots]; omega
  · exact inc.imp (fun l => by unfold visit at l; dsimp only; omega)

/- 2. A word already made of three rounds meets the rank hypothesis with nothing to spare. -/

theorem rounds_window_zero (h : Feasible w s f) (r : ThreeRounds s w) : Window w s 0 := by
  obtain ⟨x, y, z, px, py, pz, e⟩ := r
  have second : ∀ k (hk : k < y.length), visit w 1 y[k] = (s.length : Int) + k + 1 := by
    intro k hk
    have hi : y[k] ∈ s := py.mem_iff.mp (List.getElem_mem hk)
    obtain ⟨a, ha, ea⟩ := List.mem_iff_getElem.mp (px.mem_iff.mpr hi)
    obtain ⟨c, hc, ec⟩ := List.mem_iff_getElem.mp (pz.mem_iff.mpr hi)
    have sx : spots x y[k] = [a] := by rw [← ea]; exact spots_once (px.nodup_iff.mpr h.1) ha
    have sy : spots y y[k] = [k] := spots_once (py.nodup_iff.mpr h.1) hk
    have sz : spots z y[k] = [c] := by rw [← ec]; exact spots_once (pz.nodup_iff.mpr h.1) hc
    unfold visit
    rw [e, spots_append, spots_append, sx, sy, sz]
    simp [px.length_eq]
  have inc : y.Pairwise (fun a b => visit w 1 a < visit w 1 b) :=
    List.pairwise_iff_getElem.mpr (fun i j hi hj l => by rw [second i hi, second j hj]; omega)
  have zero : ∀ i ∈ s, rankOf s (visit w 1) i = visit w 1 i - (s.length : Int) := by
    intro i hi
    obtain ⟨k, hk, ek⟩ := List.mem_iff_getElem.mp (py.mem_iff.mpr hi)
    subst ek
    unfold rankOf
    rw [← py.countP_eq, countBelow inc k hk, second k hk]; omega
  constructor <;>
  · rw [Nat.le_zero, List.countP_eq_zero]
    intro i hi
    simp [zero i hi]

/-- So the nine-task witness fails Window 7 on one word only; another word of the same instance
    meets Window 0. -/
theorem example9_other_word : Window solution9 tasks9 0 :=
  rounds_window_zero example9.2.2.1 example9.2.2.2

theorem example9_counts :
    tasks9.countP (fun i => decide (visit input9 1 i - 9 < rankOf tasks9 (visit input9 1) i)) = 8 ∧
    tasks9.countP (fun i => decide (rankOf tasks9 (visit input9 1) i < visit input9 1 i - 9)) = 1 ∧
    (tasks9.erase 1).foldl (fun a i => a + (9 - gaps9 i)) 0 = 7 ∧
    prefixSize input9 tasks9 1 + 1 = 8 := by decide +kernel

/- 3. Corollaries. -/

/-- Positive gaps are not needed for the eight-task corollary. -/
theorem upToEight_any (h : Feasible w s f) (small : s.length ≤ 8) :
    ∃ w', Feasible w' s f ∧ ThreeRounds s w' := by
  have g : Feasible w s (fun i => max (f i) 1) := by
    refine ⟨h.1, h.2.1, fun i hi => ?_⟩
    obtain ⟨p, q, r, e, a, b⟩ := h.2.2 i hi
    have pw : (spots w i).Pairwise (· < ·) := List.Pairwise.filter _ List.pairwise_lt_range
    rw [e] at pw
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil] at pw
    have pq : p < q := pw.1 q (Or.inl rfl)
    have qr : q < r := pw.2.1 r (Or.inl rfl)
    refine ⟨p, q, r, e, ?_, ?_⟩ <;> dsimp only <;> omega
  obtain ⟨w', fw, rounds⟩ := upToEight g (fun i _ => by omega) small
  refine ⟨w', ⟨fw.1, fw.2.1, fun i hi => ?_⟩, rounds⟩
  obtain ⟨p, q, r, e, a, b⟩ := fw.2.2 i hi
  dsimp only at a b
  exact ⟨p, q, r, e, by omega, by omega⟩

/-- Claim A, for the groups of section 4.2 of size at most seven: Claim B applies to the word as is. -/
theorem pivot_rounds {P : T} (feas : Feasible w s f) (hP : P ∈ s)
    (bP : visit w 1 P - (s.length : Int) ≤ (prefixSize w s P : Int))
    (slack : 2 < (prefixSize w s P : Int) + 1 + (f P - s.length))
    (budget : - total (fun i => f i - (s.length : Int)) (s.erase P) ≤ 7)
    (small : prefixSize w s P + 1 ≤ 7) : ∃ w', Feasible w' s f ∧ ThreeRounds s w' :=
  claimB7 feas ((pivot_bound feas hP bP slack budget).2.1 small)

/-- The necessary conditions, also without positive gaps. -/
theorem necessary_any (h : Feasible w s f) (no : ¬ ∃ w', Feasible w' s f ∧ ThreeRounds s w') :
    9 ≤ s.length ∧ ¬ Window w s 7 := by
  refine ⟨?_, fun win => no (claimB7 h win)⟩
  exact Classical.byContradiction (fun small => no (upToEight_any h (by omega)))

/-- In the size-eight case P itself is pinned: its first visit is 5..8 and its adjusted second visit
    is five less. In the B order (0,...,7) of Fact II, some place k <= 4 therefore has A_k = k+4. -/
theorem pivot_eight {P : T} (feas : Feasible w s f) (hP : P ∈ s)
    (bP : visit w 1 P - (s.length : Int) ≤ (prefixSize w s P : Int))
    (slack : 2 < (prefixSize w s P : Int) + 1 + (f P - s.length))
    (budget : - total (fun i => f i - (s.length : Int)) (s.erase P) ≤ 7)
    (eight : prefixSize w s P + 1 = 8) :
    5 ≤ visit w 0 P ∧ visit w 0 P ≤ 8 ∧ visit w 1 P - (s.length : Int) = visit w 0 P - 5 := by
  obtain ⟨d5, _, S, inS, _, _, _, tight⟩ := (pivot_bound feas hP bP slack budget).2.2 eight
  have := tight P inS
  omega

#print axioms note_iff
#print axioms claimB_note
#print axioms note_order_exists
#print axioms rounds_window_zero
#print axioms example9_other_word
#print axioms example9_counts
#print axioms upToEight_any
#print axioms pivot_rounds
#print axioms necessary_any
#print axioms pivot_eight
end Three
