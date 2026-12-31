import PivotBound
/- S.A.I.L. • Michael S. Moniz • Astra. Expose Claude's internal count
   argument from pivot_core also at h=8, retaining the sharper right bound.
   The proof of the rank and total inequalities is adapted from Return 005. -/
namespace Three
variable {T : Type} [DecidableEq T] {w s S R : List T} {f : T → Int}
theorem pivotCounts (feas : Feasible w s f) (split : s.Perm (S ++ R))
    (early : ∀ i ∈ S, visit w 1 i - (s.length : Int) < (S.length : Int))
    (late : ∀ i ∈ R, (S.length : Int) < rankOf s (visit w 1) i ∧
        rankOf s (visit w 1) i ≤ visit w 1 i - (s.length : Int))
    (rd : total (fun i => f i - (s.length : Int)) R = -4) :
    (∀ i ∈ S, visit w 1 i - (s.length : Int) < rankOf s (visit w 1) i) ∧
    s.countP (fun i => decide (visit w 1 i - (s.length : Int) < rankOf s (visit w 1) i)) = S.length ∧
    s.countP (fun i => decide (rankOf s (visit w 1) i < visit w 1 i - (s.length : Int))) ≤ 4 := by
  have times := times_of feas
  have len : s.length = S.length + R.length := by rw [split.length_eq, List.length_append]
  have memR : ∀ i ∈ R, i ∈ s := fun i hi => split.mem_iff.mpr (List.mem_append_right _ hi)
  have uq : ∀ u : T → Int, Unique s u → Unique S u ∧ Unique R u := by
    intro u hu
    have hu' : Unique (S ++ R) u := (split.map u).nodup_iff.mp hu
    exact ⟨sub_unique (List.sublist_append_left _ _) hu',
      sub_unique (List.sublist_append_right _ _) hu'⟩
  have uv := uq _ times.2.1
  let n : Int := s.length
  let a := visit w 0
  let b := fun i => visit w 1 i - n
  let c := fun i => visit w 2 i - 2 * n
  let d := fun i => f i - n
  let m := rankOf s (visit w 1)
  have gaps : ∀ i ∈ s, 1 ≤ a i ∧ c i ≤ n ∧ a i + d i ≤ b i ∧ b i + d i ≤ c i := by
    intro i hi
    have := times.2.2.2 i hi
    simp only [a, b, c, d, n]; omega
  have shift : ∀ (l : List T) (u : T → Int) (k : Int), Unique l u → Unique l (fun i => u i - k) :=
    fun l u k hu => transformed (g := fun x => x - k) hu (fun _ _ _ _ e => by simp at e; omega)
  have um : Unique R m := by
    have nd : R.Nodup := by
      have := uv.2; unfold Unique List.Nodup at this; rw [List.pairwise_map] at this
      exact this.imp (fun ne e => ne (by rw [e]))
    refine unique_of nd (fun i hi j hj e => ?_)
    have mono : ∀ x y, y ∈ s → visit w 1 x < visit w 1 y → m x < m y := by
      intro x y hy lt
      have p := List.perm_cons_erase hy
      have le := List.countP_mono_left (l := s.erase y)
        (p := fun k => decide (visit w 1 k ≤ visit w 1 x))
        (q := fun k => decide (visit w 1 k ≤ visit w 1 y))
        (fun k _ hk => by simp at hk ⊢; omega)
      have a1 : decide (visit w 1 y ≤ visit w 1 x) = false := by simp; omega
      have a2 : decide (visit w 1 y ≤ visit w 1 y) = true := by simp
      simp only [m, rankOf]
      rw [p.countP_eq (fun k => decide (visit w 1 k ≤ visit w 1 x)),
        p.countP_eq (fun k => decide (visit w 1 k ≤ visit w 1 y)),
        List.countP_cons, List.countP_cons, a1, a2]
      simp only [Bool.false_eq_true, if_false, if_true]
      omega
    apply Classical.byContradiction
    intro ne
    have : visit w 1 i ≠ visit w 1 j := fun e' => ne (unique_inj times.2.1 (memR i hi) (memR j hj) e')
    rcases (show visit w 1 i < visit w 1 j ∨ visit w 1 j < visit w 1 i by omega) with lt | lt
    · have := mono i j (memR j hj) lt; omega
    · have := mono j i (memR i hi) lt; omega
  have mlow := low (s := R) (a := fun i => m i - (S.length : Int)) (shift _ _ _ um)
    (fun i hi => by have := (late i hi).1; simp only [m]; omega)
  have chigh := high (s := R) (b := fun i => c i - (S.length : Int) - 1)
    (shift _ _ _ (shift _ _ _ (shift _ _ _ (uq _ times.2.2.1).2)))
    (fun i hi => by have := (gaps i (memR i hi)).2.1; simp only [n] at this ⊢; omega)
  have one : total (fun _ : T => (1 : Int)) R = R.length := by
    have : ∀ l : List T, total (fun _ : T => (1 : Int)) l = l.length := by
      intro l; induction l with
      | nil => rfl
      | cons _ _ ih => simp only [total, ih, List.length_cons]; omega
    exact this R
  have em := total_sub m (fun _ => (S.length : Int)) R
  have ec1 := total_sub (fun i => c i - (S.length : Int)) (fun _ => (1 : Int)) R
  have ec2 := total_sub c (fun _ => (S.length : Int)) R
  have gc : total b R ≤ total (fun i => c i - d i) R :=
    total_le (fun i hi => by have := (gaps i (memR i hi)).2.2.2; omega)
  have egc := total_sub c d R
  have rb : - total d R ≤ 4 := by unfold d n; omega
  have inSbelow : ∀ i ∈ S, visit w 1 i - (s.length : Int) < rankOf s (visit w 1) i := by
    intro i hi
    let q := fun k => decide (visit w 1 k ≤ visit w 1 i)
    let T' := S.filter (fun k => !q k)
    have total_len : S.countP q + T'.length = S.length := by
      have e := List.length_eq_countP_add_countP q (l := S)
      have : T'.length = S.countP (fun k => !q k) := by
        simp only [T', List.countP_eq_length_filter]
      have e2 : S.countP (fun k => !q k) = S.countP (fun a => decide ¬q a = true) := by
        apply List.countP_congr; intro x _; simp
      omega
    have le_rank : S.countP q ≤ s.countP q := by
      rw [split.countP_eq, List.countP_append]; omega
    have bi := early i hi
    have few : (T'.length : Int) ≤ (S.length : Int) - 1 - b i := by
      apply Classical.byContradiction
      intro more
      have nd : (T'.map b).Nodup :=
        sub_unique List.filter_sublist (shift _ _ _ uv.1)
      have : 0 < T'.length := by simp only [b, n] at more; omega
      apply slotBound nd (b i) (by simpa using this)
      intro v hv
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv
      obtain ⟨hxS, hq⟩ := List.mem_filter.mp hx
      have := early x hxS
      simp only [q, Bool.not_eq_true', decide_eq_false_iff_not] at hq
      simp only [List.length_map, b, n] at more ⊢
      omega
    simp only [rankOf]
    have : (fun j => decide (visit w 1 j ≤ visit w 1 i)) = q := rfl
    rw [this]
    simp only [b, n] at few
    omega
  have nnR : ∀ i ∈ R, 0 ≤ b i - m i := fun i hi => by
    have := (late i hi).2; simp only [b, m, n]; omega
  have above : (R.countP (fun i => decide (0 < b i - m i)) : Int) ≤ total (fun i => b i - m i) R :=
    count_total nnR
  have eab := total_sub b m R
  have mc : total c R ≤ total m R := by
    have : total (fun _ : T => (1 : Int)) R = R.length := one
    omega
  refine ⟨inSbelow,?_,?_⟩
  · rw [split.countP_eq, List.countP_append]
    have z : R.countP (fun i => decide (visit w 1 i - (s.length : Int) < rankOf s (visit w 1) i)) = 0 :=
      List.countP_eq_zero.mpr (fun i hi => by have := (late i hi).2; simp; omega)
    rw [z,Nat.add_zero]
    exact List.countP_eq_length.mpr (fun i hi => decide_eq_true (inSbelow i hi))
  · rw [split.countP_eq, List.countP_append]
    have z : S.countP (fun i => decide (rankOf s (visit w 1) i < visit w 1 i - (s.length : Int))) = 0 :=
      List.countP_eq_zero.mpr (fun i hi => by have := inSbelow i hi; simp; omega)
    have e : R.countP (fun i => decide (rankOf s (visit w 1) i < visit w 1 i - (s.length : Int))) =
        R.countP (fun i => decide (0 < b i - m i)) := by
      apply List.countP_congr
      intro x _
      simp only [decide_eq_true_eq, b, m, n]; omega
    omega
#print axioms pivotCounts
end Three
