import SixRanks
/- Claude, Return 004, 30 December 2026. From the word of Seven Units v0.1 to Astra's time-triple
   theorem and back to a word of three rounds. Lean 4.19.0, no compiled decisions. -/
namespace Three
variable {T : Type} [DecidableEq T] {w s : List T} {f : T → Int}

/-- The slots (from 0) at which task i occurs. -/
def spots (w : List T) (i : T) : List Nat :=
  (List.range w.length).filter (fun k => decide (w[k]? = some i))

/-- 3n slots, each of the n tasks exactly three times, both gaps at least f. No wraparound. -/
def Feasible (w s : List T) (f : T → Int) : Prop :=
  s.Nodup ∧ w.length = 3 * s.length ∧
  ∀ i ∈ s, ∃ p q r : Nat, spots w i = [p, q, r] ∧ (p : Int) + f i ≤ q ∧ (q : Int) + f i ≤ r

def ThreeRounds (s w : List T) : Prop :=
  ∃ x y z : List T, x.Perm s ∧ y.Perm s ∧ z.Perm s ∧ w = x ++ y ++ z

/-- Slot number, from 1, of visit k = 0, 1, 2. -/
def visit (w : List T) (k : Nat) (i : T) : Int := ((spots w i).getD k 0 : Int) + 1

/-- Rank of i by second visit, from 1. -/
def rankOf (s : List T) (v : T → Int) (i : T) : Int := (s.countP (fun j => decide (v j ≤ v i)) : Int)

/-- At most k adjusted second visits below their rank and at most k above. -/
def Window (w s : List T) (k : Nat) : Prop :=
  s.countP (fun i => decide (visit w 1 i - (s.length : Int) < rankOf s (visit w 1) i)) ≤ k ∧
  s.countP (fun i => decide (rankOf s (visit w 1) i < visit w 1 i - (s.length : Int))) ≤ k

theorem mem_spots {i : T} {k : Nat} (h : k ∈ spots w i) : k < w.length ∧ w[k]? = some i := by
  simpa [spots] using h

omit [DecidableEq T] in
theorem unique_of (nd : s.Nodup) {u : T → Int}
    (inj : ∀ i ∈ s, ∀ j ∈ s, u i = u j → i = j) : Unique s u := by
  unfold Unique List.Nodup
  rw [List.pairwise_map]
  exact nd.imp_of_mem (fun {i j} hi hj ne e => ne (inj i hi j hj e))

theorem times_of (h : Feasible w s f) :
    Times s (visit w 0) (visit w 1) (visit w 2) f := by
  obtain ⟨nd, len, occ⟩ := h
  have own : ∀ k, k < 3 → ∀ i ∈ s, w[(spots w i).getD k 0]? = some i := by
    intro k hk i hi
    obtain ⟨p, q, r, e, _⟩ := occ i hi
    have : (spots w i).getD k 0 ∈ spots w i := by
      rw [e]
      have : k = 0 ∨ k = 1 ∨ k = 2 := by omega
      rcases this with rfl | rfl | rfl <;> simp
    exact (mem_spots this).2
  have uq : ∀ k, k < 3 → Unique s (visit w k) := by
    intro k hk
    refine unique_of nd (fun i hi j hj e => ?_)
    have e' : (spots w i).getD k 0 = (spots w j).getD k 0 := by unfold visit at e; omega
    have a := own k hk i hi
    rw [e', own k hk j hj] at a
    exact (Option.some.inj a).symm
  refine ⟨uq 0 (by omega), uq 1 (by omega), uq 2 (by omega), fun i hi => ?_⟩
  obtain ⟨p, q, r, e, g1, g2⟩ := occ i hi
  have hr : r < w.length := (mem_spots (w := w) (i := i) (k := r) (by rw [e]; simp)).1
  simp only [visit, e, List.getD_cons_zero, List.getD_cons_succ]
  omega

omit [DecidableEq T] in
theorem countBelow {v : T → Int} {t : List T} (inc : t.Pairwise (fun a b => v a < v b))
    (i : Nat) (h : i < t.length) : t.countP (fun j => decide (v j ≤ v t[i])) = i + 1 := by
  have pw := List.pairwise_iff_getElem.mp inc
  have e : t = t.take (i+1) ++ t.drop (i+1) := (List.take_append_drop _ _).symm
  have a : (t.take (i+1)).countP (fun j => decide (v j ≤ v t[i])) = i + 1 := by
    have l : (t.take (i+1)).length = i + 1 := by rw [List.length_take]; omega
    refine (List.countP_eq_length.mpr ?_).trans l
    intro x hx
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hx
    rw [List.getElem_take, decide_eq_true_eq]
    by_cases hki : k = i
    · subst hki; exact Int.le_refl _
    · exact Int.le_of_lt (pw k i (by omega) h (by omega))
  have b : (t.drop (i+1)).countP (fun j => decide (v j ≤ v t[i])) = 0 := by
    apply List.countP_eq_zero.mpr
    intro x hx
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hx
    rw [List.length_drop] at hk
    rw [List.getElem_drop, decide_eq_true_eq]
    have := pw i (i+1+k) h (by omega) (by omega)
    omega
  have := congrArg (List.countP (fun j => decide (v j ≤ v t[i]))) e
  rw [List.countP_append, a, b] at this
  omega

omit [DecidableEq T] in
theorem ascending {u : T → Int} (hu : Unique s u) :
    ∃ t : List T, t.Perm s ∧ t.Pairwise (fun a b => u a < u b) := by
  obtain ⟨d, p, hd⟩ := ordered hu
  exact ⟨d.reverse, (List.reverse_perm d).trans p.symm, List.pairwise_reverse.mpr hd⟩

omit [DecidableEq T] in
/-- A permutation row is realized by a list in which task i sits at position u i - 1. -/
theorem rowList {u : T → Int} (row : Row s u) :
    ∃ t : List T, t.Perm s ∧ ∀ (k : Nat) (h : k < t.length), u t[k] = (k : Int) + 1 := by
  obtain ⟨t, p, inc⟩ := ascending row.1
  have pw := List.pairwise_iff_getElem.mp inc
  have rng : ∀ k (h : k < t.length), 1 ≤ u t[k] ∧ u t[k] ≤ (t.length : Int) := by
    intro k h
    rw [p.length_eq]
    exact row.2 _ (p.mem_iff.mp (List.getElem_mem h))
  have lo : ∀ k (h : k < t.length), (k : Int) + 1 ≤ u t[k] := by
    intro k
    induction k with
    | zero => intro h; have := (rng 0 h).1; omega
    | succ k ih =>
      intro h
      have := ih (by omega)
      have := pw k (k+1) (by omega) h (by omega)
      omega
  have hi : ∀ m k (h : k < t.length), k + m + 1 = t.length → u t[k] ≤ (k : Int) + 1 := by
    intro m
    induction m with
    | zero => intro k h e; have := (rng k h).2; omega
    | succ m ih =>
      intro k h e
      have := ih (k+1) (by omega) (by omega)
      have := pw k (k+1) h (by omega) (by omega)
      omega
  refine ⟨t, p, fun k h => ?_⟩
  have := lo k h
  have := hi (t.length - k - 1) k h (by omega)
  omega

theorem filter_one {a : Nat} : ∀ l : List Nat, l.Nodup → a ∈ l → l.filter (fun k => decide (k = a)) = [a] := by
  intro l
  induction l with
  | nil => simp
  | cons x xs ih =>
    intro nd h
    obtain ⟨hx, hn⟩ := List.nodup_cons.mp nd
    by_cases e : x = a
    · subst e
      have : xs.filter (fun k => decide (k = x)) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro y hy; simp; intro e; subst e; exact hx hy
      simp [this]
    · have : a ∈ xs := by
        rcases List.mem_cons.mp h with h | h
        · exact absurd h.symm e
        · exact h
      rw [List.filter_cons_of_neg (by simpa using e)]
      exact ih hn this

theorem spots_once {t : List T} (nd : t.Nodup) {a : Nat} (h : a < t.length) :
    spots t t[a] = [a] := by
  unfold spots
  have : (List.range t.length).filter (fun k => decide (t[k]? = some t[a]))
      = (List.range t.length).filter (fun k => decide (k = a)) := by
    apply List.filter_congr
    intro k hk
    have hk' := List.mem_range.mp hk
    rw [List.getElem?_eq_getElem hk']
    apply decide_eq_decide.mpr
    constructor
    · intro e
      have pw := List.pairwise_iff_getElem.mp nd
      rcases Nat.lt_trichotomy k a with l | l | l
      · exact absurd (Option.some.inj e) (pw k a hk' h l)
      · exact l
      · exact absurd (Option.some.inj e).symm (pw a k h hk' l)
    · intro e; subst e; rfl
  rw [this]
  exact filter_one _ List.nodup_range (List.mem_range.mpr h)

theorem spots_append (a b : List T) (i : T) :
    spots (a ++ b) i = spots a i ++ (spots b i).map (a.length + ·) := by
  unfold spots
  rw [List.length_append, List.range_add, List.filter_append, List.filter_map]
  congr 1
  · apply List.filter_congr
    intro k hk
    rw [List.getElem?_append_left (List.mem_range.mp hk)]
  · congr 1
    apply List.filter_congr
    intro k _
    simp only [Function.comp_apply]
    rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]

theorem spots_row (nd : s.Nodup) {t : List T} {u : T → Int} (p : t.Perm s)
    (at_u : ∀ k (h : k < t.length), u t[k] = (k : Int) + 1) {i : T} (hi : i ∈ s) :
    ∃ a : Nat, spots t i = [a] ∧ u i = (a : Int) + 1 := by
  obtain ⟨a, ha, e⟩ := List.mem_iff_getElem.mp (p.mem_iff.mpr hi)
  subst e
  exact ⟨a, spots_once (p.nodup_iff.mpr nd) ha, at_u a ha⟩

/-- Three permutation rows with the gaps give a feasible word made of three rounds. -/
theorem word_of (nd : s.Nodup) (h : Scheduled s f) : ∃ w', Feasible w' s f ∧ ThreeRounds s w' := by
  obtain ⟨u, v, z, hu, hv, hz, g⟩ := h
  obtain ⟨a, pa, ea⟩ := rowList hu
  obtain ⟨b, pb, eb⟩ := rowList hv
  obtain ⟨c, pc, ec⟩ := rowList hz
  refine ⟨a ++ b ++ c, ⟨nd, ?_, fun i hi => ?_⟩, a, b, c, pa, pb, pc, rfl⟩
  · simp only [List.length_append, pa.length_eq, pb.length_eq, pc.length_eq]; omega
  obtain ⟨p, sp, hp⟩ := spots_row nd pa ea hi
  obtain ⟨q, sq, hq⟩ := spots_row nd pb eb hi
  obtain ⟨r, sr, hr⟩ := spots_row nd pc ec hi
  refine ⟨p, s.length + q, 2 * s.length + r, ?_, ?_⟩
  · rw [spots_append, spots_append, sp, sq, sr]
    simp only [List.map_cons, List.map_nil, List.length_append, pa.length_eq, pb.length_eq,
      List.cons_append, List.nil_append]
    rw [Nat.two_mul]
  · have := g i hi
    omega

/-- Rank criterion on words, for whatever width the local facts reach. -/
theorem claimB_of {k : Nat} (facts : Through k) (h : Feasible w s f) (win : Window w s k) :
    ∃ w', Feasible w' s f ∧ ThreeRounds s w' := by
  have times := times_of h
  obtain ⟨t, p, inc⟩ := ascending times.2.1
  have rk : ByRank t (rankOf s (visit w 1)) := by
    intro i hi
    unfold rankOf
    rw [← p.countP_eq, countBelow inc i hi]
    omega
  have times' : Times t (visit w 0) (visit w 1) (visit w 2) f := by
    refine ⟨(p.map _).nodup_iff.mpr times.1, (p.map _).nodup_iff.mpr times.2.1,
      (p.map _).nodup_iff.mpr times.2.2.1, fun i hi => ?_⟩
    rw [p.length_eq]
    exact times.2.2.2 i (p.mem_iff.mp hi)
  have window : RankWindow t (visit w 1) (rankOf s (visit w 1)) k := by
    refine ⟨inc, rk, ?_, ?_⟩
    · rw [p.countP_eq, p.length_eq]; exact win.1
    · rw [p.countP_eq, p.length_eq]; exact win.2
  obtain ⟨u, v, z, hu, hv, hz, g⟩ := rankSchedule facts times' window
  refine word_of h.1 ⟨u, v, z, row_perm p hu, row_perm p hv, row_perm p hz, fun i hi => ?_⟩
  have := g i (p.mem_iff.mpr hi)
  rw [p.length_eq] at this
  exact this

/-- Claim B of Seven Units v0.1 with six in place of seven. -/
theorem claimB6 (h : Feasible w s f) (win : Window w s 6) :
    ∃ w', Feasible w' s f ∧ ThreeRounds s w' := claimB_of throughSix h win

/-- With the one missing local fact, Claim B as stated. -/
theorem claimB7If (last : LocalFact 7) (h : Feasible w s f) (win : Window w s 7) :
    ∃ w', Feasible w' s f ∧ ThreeRounds s w' := by
  refine claimB_of (k := 7) (fun q hq h7 => ?_) h win
  by_cases e : q = 7
  · subst q; exact last
  · exact throughSix q hq (by omega)

#print axioms times_of
#print axioms word_of
#print axioms claimB6
#print axioms claimB7If
end Three
