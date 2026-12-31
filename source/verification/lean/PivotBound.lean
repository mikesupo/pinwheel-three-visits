import Slots
/- Claude, Return 005, 30 December 2026. Seven Units v0.1 section 4.2: the physical-slot bound on the
   group that contains P, stated on the actual word. Lean 4.19.0, no compiled decisions. -/
namespace Three
variable {T : Type} [DecidableEq T] {w s S R : List T} {f : T → Int} {P : T}

omit [DecidableEq T] in
theorem tri_split (h : Nat) (l : List T) :
    tri (h + l.length) = tri h + total (fun _ => (h : Int)) l + tri l.length := by
  induction l with
  | nil => simp [tri, total]
  | cons x xs ih =>
    simp only [List.length_cons, total]
    rw [show h + (xs.length + 1) = (h + xs.length) + 1 by omega]
    simp only [tri]
    omega

omit [DecidableEq T] in
theorem total_zero {u : T → Int} {l : List T} (nn : ∀ i ∈ l, 0 ≤ u i) (le : total u l ≤ 0) :
    ∀ i ∈ l, u i = 0 := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have h0 := nn x (by simp)
    have h1 : 0 ≤ total u xs := by
      have := total_le (s := xs) (a := fun _ => 0) (b := u) (fun i hi => nn i (by simp [hi]))
      have z : total (fun _ : T => (0 : Int)) xs = 0 := by
        clear ih this nn le; induction xs with
        | nil => rfl
        | cons _ _ ih => simp [total, ih]
      omega
    simp only [total] at le
    intro i hi
    rcases List.mem_cons.mp hi with rfl | hi
    · omega
    · exact ih (fun j hj => nn j (by simp [hj])) (by omega) i hi

omit [DecidableEq T] in
theorem count_total {u : T → Int} {l : List T} (nn : ∀ i ∈ l, 0 ≤ u i) :
    (l.countP (fun i => decide (0 < u i)) : Int) ≤ total u l := by
  induction l with
  | nil => simp [total]
  | cons x xs ih =>
    have := ih (fun j hj => nn j (by simp [hj]))
    have := nn x (by simp)
    simp only [total, List.countP_cons, decide_eq_true_eq]
    split <;> omega

/-- The spots of one task are listed in increasing order, so visits are strictly ordered. -/
theorem visits_increase (h : Feasible w s f) {i : T} (hi : i ∈ s) :
    visit w 0 i < visit w 1 i ∧ visit w 1 i < visit w 2 i := by
  obtain ⟨p, q, r, e, _⟩ := h.2.2 i hi
  have pw : (spots w i).Pairwise (· < ·) := List.Pairwise.filter _ List.pairwise_lt_range
  rw [e] at pw
  simp only [List.pairwise_cons, List.mem_cons, List.mem_singleton, List.not_mem_nil] at pw
  have pq : p < q := pw.1 q (Or.inl rfl)
  have qr : q < r := pw.2.1 r (Or.inl rfl)
  simp only [visit, e, List.getD_cons_zero, List.getD_cons_succ]
  omega

/-- If h second visits lie before slot n+h, the first visits sum to at least tri n + h. -/
theorem first_total (h : Feasible w s f) (sub : ∀ i ∈ S, i ∈ s) (uS : Unique S (visit w 1))
    (early : ∀ i ∈ S, visit w 1 i < (s.length : Int) + S.length) (pos : 0 < S.length) :
    tri s.length + S.length ≤ total (visit w 0) s := by
  have times := times_of h
  have late : ∃ i ∈ s, (s.length : Int) + S.length ≤ visit w 0 i := by
    apply Classical.byContradiction
    intro no
    have nd : (s.map (visit w 0) ++ S.map (visit w 1)).Nodup := by
      refine List.pairwise_append.mpr ⟨times.1, uS, ?_⟩
      intro a ha b hb e
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hb
      have e' : (spots w x).getD 0 0 = (spots w y).getD 1 0 := by unfold visit at e; omega
      have own := slotOwner h hx (k := 0) (by omega)
      rw [e', slotOwner h (sub y hy) (k := 1) (by omega)] at own
      have : y = x := Option.some.inj own
      subst this
      have := (visits_increase h hx).1
      omega
    apply slotBound nd 0 (by simp; omega)
    intro v hv
    simp only [List.length_append, List.length_map]
    rcases List.mem_append.mp hv with hv | hv
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv
      have := (times.2.2.2 x hx).1
      have : ¬ (s.length : Int) + S.length ≤ visit w 0 x := fun c => no ⟨x, hx, c⟩
      omega
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hv
      have := early y hy
      have : 0 < visit w 1 y := by unfold visit; omega
      omega
  obtain ⟨i, hi, big⟩ := late
  have p := List.perm_cons_erase hi
  have u := (p.map (visit w 0)).nodup_iff.mp times.1
  rw [List.map_cons, List.nodup_cons] at u
  have rest := low (s := s.erase i) (a := visit w 0) u.2
    (fun j hj => (times.2.2.2 j (List.mem_of_mem_erase hj)).1)
  rw [total_perm (visit w 0) p]
  have len := p.length_eq
  rw [List.length_cons] at len
  rw [len]
  simp only [total, tri]
  omega

/-- Section 4.2. S holds the h tasks whose adjusted second visit is at most h-1; every other task
    sits at or above its rank, after all of S. P is in S and h + d_P > 2 (rule (3)). -/
theorem pivot_core (feas : Feasible w s f) (split : s.Perm (S ++ R)) (inS : P ∈ S)
    (early : ∀ i ∈ S, visit w 1 i - (s.length : Int) < (S.length : Int))
    (late : ∀ i ∈ R, (S.length : Int) < rankOf s (visit w 1) i ∧
        rankOf s (visit w 1) i ≤ visit w 1 i - (s.length : Int))
    (slack : 2 < (S.length : Int) + (f P - s.length))
    (budget : - total (fun i => f i - (s.length : Int)) (s.erase P) ≤ 7) :
    S.length ≤ 8 ∧
    (S.length ≤ 7 → Window w s 7) ∧
    (S.length = 8 → f P - (s.length : Int) = -5 ∧
      total (fun i => f i - (s.length : Int)) (S.erase P) = -3 ∧
      total (fun i => f i - (s.length : Int)) R = -4 ∧
      ∀ i ∈ S, 1 ≤ visit w 0 i ∧ visit w 0 i ≤ 8 ∧
        0 ≤ visit w 1 i - (s.length : Int) ∧ visit w 1 i - (s.length : Int) ≤ 7 ∧
        visit w 1 i - (s.length : Int) = visit w 0 i + (f i - (s.length : Int))) := by
  have times := times_of feas
  have len : s.length = S.length + R.length := by rw [split.length_eq, List.length_append]
  have hpos : 0 < S.length := List.length_pos_of_mem inS
  have memS : ∀ i ∈ S, i ∈ s := fun i hi => split.mem_iff.mpr (List.mem_append_left _ hi)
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
  -- first visits
  have ft := first_total feas memS uv.1 (fun i hi => by have := early i hi; omega) hpos
  -- the tasks outside the group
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
  have top : ∀ i ∈ R, m i ≤ n := by
    intro i _
    have := List.countP_le_length (l := s) (p := fun k => decide (visit w 1 k ≤ visit w 1 i))
    simp only [m, n, rankOf]; omega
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
  have tsn := tri_split S.length R
  rw [← len] at tsn
  have gc : total b R ≤ total (fun i => c i - d i) R :=
    total_le (fun i hi => by have := (gaps i (memR i hi)).2.2.2; omega)
  have ga : total a R ≤ total (fun i => b i - d i) R :=
    total_le (fun i hi => by have := (gaps i (memR i hi)).2.2.1; omega)
  have egc := total_sub c d R
  have ega := total_sub b d R
  -- the group
  have lowS := low (s := S) (a := a) (uq _ times.1).1 (fun i hi => (gaps i (memS i hi)).1)
  have highS := high (s := S) (b := b) (shift _ _ _ uv.1)
    (fun i hi => by have := early i hi; simp only [b, n]; omega)
  have gS : total a S ≤ total (fun i => b i - d i) S :=
    total_le (fun i hi => by have := (gaps i (memS i hi)).2.2.1; omega)
  have egS := total_sub b d S
  have dS : total d S = d P + total d (S.erase P) := by
    rw [total_perm d (List.perm_cons_erase inS)]; rfl
  have dAll : total d (s.erase P) = total d (S.erase P) + total d R := by
    have p := split.erase P
    rw [List.erase_append_left _ inS] at p
    rw [total_perm d p, total_append]
  have aAll : total a s = total a S + total a R := by rw [total_perm a split, total_append]
  have dP : d P = f P - n := rfl
  have budget' : - total d (s.erase P) ≤ 7 := budget
  have slack' : 2 < (S.length : Int) + d P := slack
  have ft' : tri s.length + S.length ≤ total a s := ft
  have four : (S.length : Int) + d P ≤ - total d (S.erase P) := by omega
  have five : (S.length : Int) + d P ≤
      - total d (S.erase P) + 2 * (- total d R) - S.length := by omega
  have rb : - total d R ≤ 4 := by omega
  have h8 : S.length ≤ 8 := by omega
  refine ⟨h8, fun h7 => ?_, fun e8 => ?_⟩
  · -- below rank: exactly the group; above rank: at most the deletion sum outside it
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
    constructor
    · rw [split.countP_eq, List.countP_append]
      have z : R.countP (fun i => decide (visit w 1 i - (s.length : Int) < rankOf s (visit w 1) i)) = 0 :=
        List.countP_eq_zero.mpr (fun i hi => by have := (late i hi).2; simp; omega)
      have := List.countP_le_length (l := S)
        (p := fun i => decide (visit w 1 i - (s.length : Int) < rankOf s (visit w 1) i))
      omega
    · rw [split.countP_eq, List.countP_append]
      have z : S.countP (fun i => decide (rankOf s (visit w 1) i < visit w 1 i - (s.length : Int))) = 0 :=
        List.countP_eq_zero.mpr (fun i hi => by have := inSbelow i hi; simp; omega)
      have e : R.countP (fun i => decide (rankOf s (visit w 1) i < visit w 1 i - (s.length : Int))) =
          R.countP (fun i => decide (0 < b i - m i)) := by
        apply List.countP_congr
        intro x _
        simp only [decide_eq_true_eq, b, m, n]; omega
      omega
  · have dP5 : d P = -5 := by omega
    have sa : total a S = tri S.length := by
      rw [e8] at lowS highS ft ⊢; omega
    have sb : total b S = tri S.length - S.length := by omega
    have l3 : total d (S.erase P) = -3 := by omega
    have r4 : total d R = -4 := by omega
    refine ⟨dP5, l3, r4, fun i hi => ?_⟩
    have p := List.perm_cons_erase hi
    have elen : (S.erase i).length + 1 = S.length := by
      rw [p.length_eq, List.length_cons]
    have ua : Unique (i :: S.erase i) a := (p.map a).nodup_iff.mp (uq _ times.1).1
    have ub : Unique (i :: S.erase i) b := (p.map b).nodup_iff.mp (shift _ _ _ uv.1)
    have ra := low (s := S.erase i) (a := a) (sub_unique (List.sublist_cons_self _ _) ua)
      (fun j hj => (gaps j (memS j (List.mem_of_mem_erase hj))).1)
    have rb' := high (s := S.erase i) (b := fun j => b j - 1)
      (shift _ _ _ (sub_unique (List.sublist_cons_self _ _) ub))
      (fun j hj => by
        have := early j (List.mem_of_mem_erase hj)
        simp only [b, n]; omega)
    have erb := total_sub b (fun _ => (1 : Int)) (S.erase i)
    have ones : total (fun _ : T => (1 : Int)) (S.erase i) = (S.erase i).length := by
      have : ∀ l : List T, total (fun _ : T => (1 : Int)) l = l.length := by
        intro l; induction l with
        | nil => rfl
        | cons _ _ ih => simp only [total, ih, List.length_cons]; omega
      exact this _
    have ta : total a S = a i + total a (S.erase i) := by rw [total_perm a p]; rfl
    have tb : total b S = b i + total b (S.erase i) := by rw [total_perm b p]; rfl
    have ts : tri S.length = tri (S.erase i).length + S.length := by
      rw [← elen]; simp only [tri]; omega
    have tight : total (fun j => b j - a j - d j) S ≤ 0 := by
      have e1 : total (fun j => b j - a j - d j) S = total (fun j => b j - a j) S - total d S :=
        total_sub (fun j => b j - a j) d S
      have e2 : total (fun j => b j - a j) S = total b S - total a S := total_sub b a S
      omega
    have z : b i - a i - d i = 0 := total_zero (u := fun j => b j - a j - d j)
      (fun j hj => by
        have g := (gaps j (memS j hj)).2.2.1
        show 0 ≤ b j - a j - d j
        omega) tight i hi
    have g := (gaps i (memS i hi)).1
    have bi : b i < (S.length : Int) := early i hi
    show 1 ≤ a i ∧ a i ≤ 8 ∧ 0 ≤ b i ∧ b i ≤ 7 ∧ b i = a i + d i
    omega

/-- Number of tasks other than P whose adjusted second visit is at most their rank among those. -/
def prefixSize (w s : List T) (P : T) : Nat :=
  (s.erase P).countP (fun i =>
    decide (visit w 1 i - (s.length : Int) ≤ rankOf (s.erase P) (visit w 1) i))

/-- The sorting step of section 4: with b_P < h the word satisfies the hypotheses of pivot_core. -/
theorem pivot_split (feas : Feasible w s f) (hP : P ∈ s)
    (bP : visit w 1 P - (s.length : Int) ≤ (prefixSize w s P : Int)) :
    ∃ S R, s.Perm (S ++ R) ∧ P ∈ S ∧ S.length = prefixSize w s P + 1 ∧
      (∀ i ∈ S, visit w 1 i - (s.length : Int) < (S.length : Int)) ∧
      (∀ i ∈ R, (S.length : Int) < rankOf s (visit w 1) i ∧
        rankOf s (visit w 1) i ≤ visit w 1 i - (s.length : Int)) := by
  have times := times_of feas
  have p0 := List.perm_cons_erase hP
  have u1 : Unique (s.erase P) (visit w 1) := sub_unique List.erase_sublist times.2.1
  obtain ⟨t, pt, inc⟩ := ascending u1
  let r := rankOf (s.erase P) (visit w 1)
  have rk : ByRank t r := by
    intro i hi
    simp only [r, rankOf]
    rw [← pt.countP_eq, countBelow inc i hi]; omega
  have mono := orderedDiff (b := visit w 1) (r := r) inc rk
  obtain ⟨X, Y, e, hX, hY⟩ := cut (u := fun x => visit w 1 x - r x) mono ((s.length : Int) + 1)
  have size : prefixSize w s P = X.length := by
    unfold prefixSize
    rw [← pt.countP_eq, e, List.countP_append]
    have x1 : X.countP (fun i => decide (visit w 1 i - (s.length : Int) ≤ r i)) = X.length :=
      List.countP_eq_length.mpr (fun i hi => by have := hX i hi; simp; omega)
    have y0 : Y.countP (fun i => decide (visit w 1 i - (s.length : Int) ≤ r i)) = 0 :=
      List.countP_eq_zero.mpr (fun i hi => by have := hY i hi; simp; omega)
    show X.countP (fun i => decide (visit w 1 i - (s.length : Int) ≤ r i)) +
      Y.countP (fun i => decide (visit w 1 i - (s.length : Int) ≤ r i)) = X.length
    omega
  have perm : s.Perm ((P :: X) ++ Y) := by
    rw [List.cons_append, ← e]
    exact p0.trans (pt.symm.cons P)
  have parts := rankParts (L := X) (M := []) (R := Y) (r := r) (by rw [List.nil_append, ← e]; exact rk)
  have rX : ∀ i ∈ X, r i ≤ (X.length : Int) := by
    intro i hi
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hi
    have := parts.1 k hk
    omega
  have rY : ∀ i ∈ Y, (X.length : Int) < r i := by
    intro i hi
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hi
    have := parts.2.2 k hk
    simp only [List.length_nil] at this
    omega
  refine ⟨P :: X, Y, perm, by simp, by simp [size], ?_, ?_⟩
  · intro i hi
    rw [size] at bP
    rcases List.mem_cons.mp hi with rfl | hi
    · simp only [List.length_cons]; omega
    · have := hX i hi
      have := rX i hi
      simp only [List.length_cons]; omega
  · intro i hi
    have yi := hY i hi
    have ri := rY i hi
    have before : visit w 1 P ≤ visit w 1 i := by
      rw [size] at bP; omega
    have rankAll : rankOf s (visit w 1) i = r i + 1 := by
      simp only [r, rankOf]
      rw [p0.countP_eq, List.countP_cons]
      simp only [decide_eq_true before, if_true]
      omega
    rw [rankAll]
    simp only [List.length_cons]
    omega

/-- Section 4.2 from the word: rule (3) is b_P < h and h + d_P > 2, with h = prefixSize + 1. -/
theorem pivot_bound (feas : Feasible w s f) (hP : P ∈ s)
    (bP : visit w 1 P - (s.length : Int) ≤ (prefixSize w s P : Int))
    (slack : 2 < (prefixSize w s P : Int) + 1 + (f P - s.length))
    (budget : - total (fun i => f i - (s.length : Int)) (s.erase P) ≤ 7) :
    prefixSize w s P + 1 ≤ 8 ∧
    (prefixSize w s P + 1 ≤ 7 → Window w s 7) ∧
    (prefixSize w s P + 1 = 8 → f P - (s.length : Int) = -5 ∧
      - total (fun i => f i - (s.length : Int)) (s.erase P) = 7 ∧
      ∃ S : List T, P ∈ S ∧ S.length = 8 ∧ S.Nodup ∧ (∀ i ∈ S, i ∈ s) ∧
        ∀ i ∈ S, 1 ≤ visit w 0 i ∧ visit w 0 i ≤ 8 ∧
          0 ≤ visit w 1 i - (s.length : Int) ∧ visit w 1 i - (s.length : Int) ≤ 7 ∧
          visit w 1 i - (s.length : Int) = visit w 0 i + (f i - (s.length : Int))) := by
  obtain ⟨S, R, perm, inS, size, early, late⟩ := pivot_split feas hP bP
  have core := pivot_core feas perm inS early late (by rw [size]; omega) budget
  rw [size] at core
  refine ⟨core.1, core.2.1, fun e => ?_⟩
  obtain ⟨d5, l3, r4, tight⟩ := core.2.2 e
  have both : total (fun i => f i - (s.length : Int)) (s.erase P) = -7 := by
    have p := perm.erase P
    rw [List.erase_append_left _ inS] at p
    rw [total_perm _ p, total_append, l3, r4]; rfl
  refine ⟨d5, by omega, S, inS, by omega, ?_, fun i hi => perm.mem_iff.mpr (List.mem_append_left _ hi), tight⟩
  exact ((perm.nodup_iff.mp feas.1).sublist (List.sublist_append_left _ _))

#print axioms first_total
#print axioms pivot_core
#print axioms pivot_split
#print axioms pivot_bound
end Three
