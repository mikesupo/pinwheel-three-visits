import Lift8
import Balance
import Scope
/- S.A.I.L. • Michael S. Moniz • Astra. Forward inclusion rule, Seven Units
   §4.2. Left and right repairs meet at a common row. This specializes
   sortedRounds and uses the actual task order recovered by Claude's Word. -/
namespace Three
variable {T : Type} {s : List T} {a b c d r : T → Int} {P : T}

theorem pinnedRounds (fact : PinnedFact)
    (z : Data s a b c d) (inc : s.Pairwise (fun x y => b x < b y))
    (rk : ByRank s r)
    (lo : s.countP (fun x => decide (b x < r x)) = 8)
    (hi : s.countP (fun x => decide (r x < b x)) ≤ 4)
    (bd : ∀ x ∈ s, b x < r x → 1 ≤ a x ∧ a x ≤ 8 ∧ 0 ≤ b x)
    (inP : P ∈ s) (bl : b P < r P) (diff : b P = a P - 5) :
    Rounds s d := by
  obtain ⟨X,Y,Z,e,hX,hY,hZ⟩ := splitEnds inc rk
  subst s
  let n : Int := (X ++ (Y ++ Z)).length
  have hn : n = (X.length : Int) + Y.length + Z.length := by simp [n]; omega
  have subX := List.sublist_append_left X (Y ++ Z)
  have subZ := (List.sublist_append_right Y Z).trans (List.sublist_append_right X _)
  have nd : (X ++ (Y ++ Z)).Nodup := by
    exact inc.imp (fun h e => by subst_vars; omega)
  have xlen : X.length = 8 := by
    have he : X.countP (fun x => decide (b x < r x)) = X.length :=
      List.countP_eq_length.mpr (fun x hx => decide_eq_true (hX x hx))
    have he' : (Y ++ Z).countP (fun x => decide (b x < r x)) = 0 := by
      apply List.countP_eq_zero.mpr
      intro x hx
      simp only [decide_eq_true_eq]
      rcases List.mem_append.mp hx with h|h
      · have := hY x h; omega
      · have := hZ x h; omega
    rw [List.countP_append,he,he',Nat.add_zero] at lo
    exact lo
  have mem : P ∈ X := by
    simp only [List.mem_append] at inP
    rcases inP with h|h|h
    · exact h
    · have := hY P h; omega
    · have := hZ P h; omega
  have zlen : Z.reverse.length ≤ 4 := by
    have he : Z.countP (fun x => decide (r x < b x)) = Z.length :=
      List.countP_eq_length.mpr (fun x hx => decide_eq_true (hZ x hx))
    rw [List.length_reverse,← he]
    exact Nat.le_trans subZ.countP_le hi
  have lowX : ∀ i (h : i < X.length), b X[i] ≤ (i : Int) := by
    intro i h
    have := hX _ (List.getElem_mem h)
    have := (rankParts rk).1 i h
    omega
  have lowZ : ∀ i (h : i < Z.reverse.length), flip n b Z.reverse[i] ≤ (i : Int) := by
    intro i h
    have hz : Z.length - 1 - i < Z.length := by simp at h; omega
    have := hZ _ (List.getElem_mem hz)
    have := (rankParts rk).2.2 (Z.length - 1 - i) hz
    rw [List.getElem_reverse]
    simp only [List.length_reverse] at h
    unfold flip; omega
  obtain ⟨l,hl⟩ := repairEight fact (nd.sublist subX) (sub_unique subX z.fst)
    (inc.sublist subX) lowX xlen (fun x hx => bd x (subX.subset hx) (hX x hx)) mem diff
  have zr := mirror z (n:=n) rfl
  have hu : Unique Z.reverse (flip n c) :=
    ((List.reverse_perm Z).map _).nodup_iff.mpr (sub_unique subZ zr.fst)
  have iz : Z.reverse.Pairwise (fun x y => flip n b x < flip n b y) := by
    apply List.pairwise_reverse.mpr
    apply (inc.sublist subZ).imp
    intro i j h
    unfold flip; omega
  obtain ⟨u,hr⟩ := repair ((List.reverse_perm Z).nodup_iff.mpr (nd.sublist subZ)) hu
    (fun x hx => (zr.valid x (subZ.subset (List.mem_reverse.mp hx))).1)
    iz lowZ (fun h => throughSix _ h (by omega))
  exact joinEnds z rk hY hl hr

variable [DecidableEq T] {w : List T} {f : T → Int}

/-- Claim A in forward time whenever rule (3) places P with the low tasks. -/
theorem takenIf (fact : PinnedFact) (feas : Feasible w s f) (hP : P ∈ s)
    (bP : visit w 1 P - (s.length : Int) ≤ (prefixSize w s P : Int))
    (slack : 2 < (prefixSize w s P : Int) + 1 + (f P - s.length))
    (budget : - total (fun i => f i - (s.length : Int)) (s.erase P) ≤ 7) :
    ∃ w', Feasible w' s f ∧ ThreeRounds s w' := by
  obtain ⟨S,R,perm,mem,len,early,late⟩ := pivot_split feas hP bP
  obtain ⟨le,small,large⟩ := pivot_core feas perm mem early late (by rw [len]; omega) budget
  by_cases e : S.length ≤ 7
  · exact claimB7 feas (small e)
  have eight : S.length = 8 := by omega
  obtain ⟨dP,_,rd,boxes⟩ := large eight
  obtain ⟨allS,lc,rc⟩ := pivotCounts feas perm early late rd
  rw [eight] at lc
  let n : Int := s.length
  let a := visit w 0
  let v := visit w 1
  let b := fun x => v x - n
  let c := fun x => visit w 2 x - 2*n
  let r := rankOf s v
  let d := fun i => f i - n
  have times := times_of feas
  obtain ⟨t,pt,inc⟩ := ascending times.2.1
  have rk : ByRank t r := by
    intro i hi
    unfold r rankOf v
    rw [← pt.countP_eq, countBelow inc i hi]
    omega
  have z : Data s a b c d := by
    refine ⟨times.1, transformed (g:=fun z => z-n) times.2.1 ?_,
      transformed (g:=fun z => z-2*n) times.2.2.1 ?_,?_⟩
    · intro i _ j _ he; dsimp at he; omega
    · intro i _ j _ he; dsimp at he; omega
    intro x hx
    have := times.2.2.2 x hx
    unfold a b c d v n; omega
  have incb : t.Pairwise (fun i j => b i < b j) := by
    apply inc.imp
    intro i j he
    unfold b v; omega
  have bd : ∀ i ∈ t, b i < r i → 1 ≤ a i ∧ a i ≤ 8 ∧ 0 ≤ b i := by
    intro i hi hh
    rcases List.mem_append.mp (perm.mem_iff.mp (pt.mem_iff.mp hi)) with h|h
    · have g := boxes i h
      exact ⟨g.1,g.2.1,g.2.2.1⟩
    · exact False.elim ((Int.not_lt.mpr (late i h).2) hh)
  have eqP : b P = a P - 5 := by
    have := (boxes P mem).2.2.2.2
    unfold b v n a; omega
  obtain ⟨x,y,u,hx,hy,hu,hg⟩ := pinnedRounds fact (data_perm z pt.symm) incb rk
    (by rw [pt.countP_eq]; exact lc) (by rw [pt.countP_eq]; exact rc)
    bd (pt.mem_iff.mpr hP) (allS P mem) eqP
  refine word_of feas.1 ⟨x,y,u,row_perm pt hx,row_perm pt hy,row_perm pt hu,?_⟩
  intro i hi
  have := hg i (pt.mem_iff.mpr hi)
  unfold d n at this; omega

#print axioms pinnedRounds
#print axioms takenIf
end Three
