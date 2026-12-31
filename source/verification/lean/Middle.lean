import Stay
/- S.A.I.L. • Michael S. Moniz • Astra • Seven Units §4.1.
   The pivot keeps column |L|+1. The left and right rows are independent. -/
namespace Three
variable {T : Type} {L R : List T} {P : T} {a b c d : T → Int}

theorem centerSafe {G : List T} {x : T}
    (first : 1 ≤ a x) (gap : a x + d x ≤ b x)
    (safe : b x < (G.length : Int)+1 → (G.length : Int)+1 + d x ≤ 2) :
    (G.length : Int)+1 ≤ b x ∨ (G.length : Int)+1 + d x ≤ limitOf G := by
  unfold limitOf; split <;> omega

theorem stayRounds (z : Data (L ++ P :: R) a b c d)
    (incL : L.Pairwise (fun x y => b x < b y))
    (incR : R.Pairwise (fun x y => b x < b y))
    (topL : ∀ i ∈ L, b i ≤ (L.length : Int))
    (topR : ∀ i ∈ R, (L.length : Int)+2 ≤ b i)
    (budget : -total d L - total d R ≤ 7)
    (safeL : b P < (L.length : Int)+1 → (L.length : Int)+1+d P ≤ 2)
    (safeR : (L.length : Int)+1 < b P → (R.length : Int)+1+d P ≤ 2) :
    Rounds (L ++ P :: R) d := by
  classical
  let n : Int := (L ++ P :: R).length
  have hn : n = (L.length : Int) + 1 + R.length := by simp [n]; omega
  have sl := List.sublist_append_left L (P::R)
  have sr := (List.sublist_cons_self P R).trans (List.sublist_append_right L _)
  have memP : P ∈ L ++ P :: R := by simp
  have zr := mirror z (n:=n) rfl
  have sz := endDeficit (d:=d) (sub_unique sl z.fst)
    (fun i hi => (z.valid i (sl.subset hi)).1)
    (fun i hi => (z.valid i (sl.subset hi)).2.2.1) incL topL
  have subr : ∀ i ∈ R.reverse, i ∈ L ++ P :: R :=
    fun i hi => sr.subset (List.mem_reverse.mp hi)
  have hu : Unique R.reverse (flip n c) :=
    ((List.reverse_perm R).map _).nodup_iff.mpr (sub_unique sr zr.fst)
  have iz : R.reverse.Pairwise (fun x y => flip n b x < flip n b y) := by
    apply List.pairwise_reverse.mpr
    apply incR.imp
    intro i j he; unfold flip; omega
  have tz : ∀ i ∈ R.reverse, flip n b i ≤ (R.reverse.length : Int) := by
    intro i hi
    have := topR i (List.mem_reverse.mp hi)
    rw [List.length_reverse]; unfold flip; omega
  have dz := endDeficit (d:=d) hu
    (fun i hi => (zr.valid i (subr i hi)).1)
    (fun i hi => (zr.valid i (subr i hi)).2.2.1) iz tz
  have sumR := total_perm d (List.reverse_perm R)
  obtain ⟨l,hl⟩ := sz.2 (by have := dz.1; omega)
  obtain ⟨u,hr⟩ := dz.2 (by have := sz.1; omega)
  let y := fun i => if i ∈ L then l i else if i ∈ R then flip n u i else (L.length : Int)+1
  have nd : (L ++ P :: R).Nodup := by
    have h := z.mid
    unfold Unique List.Nodup at h
    rw [List.pairwise_map] at h
    exact h.imp (fun ne e => ne (congrArg b e))
  have sep := List.pairwise_append.mp nd
  have pL : P ∉ L := fun h => sep.2.2 P h P (by simp) rfl
  have pR : P ∉ R := (List.nodup_cons.mp sep.2.1).1
  have yp : y P = (L.length : Int)+1 := by simp [y,pL,pR]
  have yl : ∀ x ∈ L, y x = l x := fun x hx => by simp [y,hx]
  have yr : ∀ x ∈ R, y x = flip n u x := by
    intro x hx
    have h : x ∉ L := fun he => sep.2.2 x he x (List.mem_cons_of_mem _ hx) rfl
    simp [y,h,hx]
  have bl : ∀ x ∈ L, 1 ≤ y x ∧ y x ≤ (L.length : Int) ∧ b x ≤ y x := by
    intro x hx; rw [yl x hx]
    exact ⟨(hl.1.2 x hx).1,(hl.1.2 x hx).2,hl.2.1 x hx⟩
  have br : ∀ x ∈ R, (L.length : Int)+1 < y x ∧ y x ≤ n ∧ y x ≤ b x := by
    intro x hx
    have h1 := hr.1.2 x (List.mem_reverse.mpr hx)
    have h2 := hr.2.1 x (List.mem_reverse.mpr hx)
    rw [yr x hx]
    simp only [List.length_reverse,flip] at h1 h2 ⊢
    omega
  have row : Row (L ++ P :: R) y := by
    constructor
    · unfold Unique List.Nodup
      rw [List.pairwise_map,List.pairwise_append,List.pairwise_cons]
      refine ⟨?_,⟨?_,?_⟩,?_⟩
      · have h := hl.1.1
        unfold Unique List.Nodup at h
        rw [List.pairwise_map] at h
        exact h.imp_of_mem (fun {x z} hx hz hne => by rw [yl x hx,yl z hz]; exact hne)
      · intro x hx; have := br x hx; omega
      · have h := hr.1.1
        unfold Unique List.Nodup at h
        rw [List.pairwise_map,List.pairwise_reverse] at h
        apply h.imp_of_mem
        intro x w hx hw hne
        rw [yr x hx,yr w hw]
        unfold flip; omega
      · intro x hx w hw
        have := bl x hx
        rcases List.mem_cons.mp hw with e|h
        · subst w; omega
        · have := br w h; omega
    · intro x hx
      change 1 ≤ y x ∧ y x ≤ n
      simp only [List.mem_append,List.mem_cons] at hx
      rcases hx with h | h | h
      · have := bl x h; omega
      · subst x; omega
      · have := br x h; omega
  refine assemble z row (hl.2.2 _ d y (Or.inl sl) yl ?_)
    (hr.2.2 _ d (flip n y) (Or.inr (by rw [List.reverse_reverse]; exact sr)) ?_ ?_)
  · intro x hx h
    rcases List.mem_cons.mp ((List.mem_append.mp hx).resolve_left h) with he|he
    · subst x
      rw [yp]
      exact centerSafe (z.valid P memP).1 (z.valid P memP).2.2.1 safeL
    · exact Or.inl (br x he).2.2
  · intro x hx
    rw [flip,yr x (List.mem_reverse.mp hx)]
    unfold flip; omega
  · intro x hx h
    simp only [List.mem_append,List.mem_cons] at hx
    rcases hx with hh|hh|hh
    · left; have := bl x hh; unfold flip; omega
    · subst x
      have rightSafe : flip n b P < (R.reverse.length : Int)+1 →
          (R.reverse.length : Int)+1 + d P ≤ 2 := by
        rw [List.length_reverse]; unfold flip; omega
      have ep : flip n y P = (R.reverse.length : Int)+1 := by
        rw [List.length_reverse]; unfold flip; omega
      rw [ep]
      exact centerSafe (zr.valid P memP).1 (zr.valid P memP).2.2.1 rightSafe
    · exact False.elim (h (List.mem_reverse.mpr hh))
#print axioms stayRounds
end Three
