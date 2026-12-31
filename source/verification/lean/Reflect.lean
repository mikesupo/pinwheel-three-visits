import Taken
/- S.A.I.L. • Michael S. Moniz • Astra. The opposite inclusion case is the
   forward case on the reversed input. The output need only be feasible for
   the same tasks and gaps, so no prescribed output orientation is needed. -/
namespace Three
variable {T : Type} [DecidableEq T] {w s : List T} {f : T → Int} {P : T}

theorem reverseSlots (h : Feasible w s f) {i : T} (hi : i ∈ s) :
    (∃ p q r : Nat, spots w.reverse i = [p,q,r] ∧ (p : Int) + f i ≤ q ∧ (q : Int) + f i ≤ r) ∧
    visit w.reverse 1 i = 3*(s.length : Int)+1-visit w 1 i := by
  obtain ⟨p,q,r,e,hp,hq⟩ := h.2.2 i hi
  have cnt : w.reverse.count i = 3 := by rw [List.count_reverse,← length_spots,e]; rfl
  obtain ⟨x,y,z,g,xy,yz⟩ := three_spots cnt
  have orig (j : Nat) (hj : j ∈ [x,y,z]) :
      j < w.length ∧ (w.length-1-j = p ∨ w.length-1-j = q ∨ w.length-1-j = r) := by
    rw [← g] at hj
    obtain ⟨lt,atj⟩ := mem_spots hj
    rw [List.length_reverse] at lt
    rw [List.getElem?_reverse lt] at atj
    have hh := in_spots.mpr atj
    rw [e] at hh
    exact ⟨lt,by simpa using hh⟩
  have pw : (spots w i).Pairwise (· < ·) := List.Pairwise.filter _ List.pairwise_lt_range
  rw [e] at pw
  simp only [List.pairwise_cons,List.mem_cons,List.not_mem_nil] at pw
  have pq := pw.1 q (Or.inl rfl)
  have qr := pw.2.1 r (Or.inl rfl)
  have hx := orig x (by simp)
  have hy := orig y (by simp)
  have hz := orig z (by simp)
  have ex : x+r+1 = w.length := by omega
  have ey : y+q+1 = w.length := by omega
  have ez : z+p+1 = w.length := by omega
  have len := h.2.1
  refine ⟨⟨x,y,z,g,by omega,by omega⟩,?_⟩
  simp only [visit,e,g,List.getD_cons_zero,List.getD_cons_succ]
  omega

theorem reverseFeasible (h : Feasible w s f) : Feasible w.reverse s f :=
  ⟨h.1,by rw [List.length_reverse,h.2.1],fun _ hi => (reverseSlots h hi).1⟩

theorem reverseRank (h : Feasible w s f) {l : List T} (sub : l.Sublist s) {i : T} (hi : i ∈ l) :
    rankOf l (visit w.reverse 1) i + rankOf l (visit w 1) i = (l.length : Int)+1 := by
  let a := fun j => decide (visit w 1 j ≤ visit w 1 i)
  let b := fun j => decide (visit w.reverse 1 j ≤ visit w.reverse 1 i)
  have p := List.perm_cons_erase hi
  have hl := p.length_eq
  rw [List.length_cons] at hl
  have nd := h.1.sublist sub
  have hh := List.length_eq_countP_add_countP a (l:=l.erase i)
  have cc : (l.erase i).countP b = (l.erase i).countP (fun j => decide ¬a j = true) := by
    apply List.countP_congr
    intro j hj
    obtain ⟨ne,hm⟩ := nd.mem_erase_iff.mp hj
    have xi := sub.subset hi
    have xj := sub.subset hm
    have diff : visit w 1 j ≠ visit w 1 i :=
      fun eq => ne (unique_inj (times_of h).2.1 xj xi eq)
    simp only [a,b,decide_eq_true_eq,(reverseSlots h xi).2,(reverseSlots h xj).2]
    omega
  change (l.countP b : Int) + l.countP a = _
  rw [p.countP_eq b,p.countP_eq a,List.countP_cons,List.countP_cons,cc]
  have ha : a i = true := by simp [a]
  have hb : b i = true := by simp [b]
  rw [if_pos hb,if_pos ha]
  omega

theorem reversePrefix (h : Feasible w s f) (hp : P ∈ s) :
    prefixSize w.reverse s P + prefixSize w s P + 1 = s.length := by
  let a := fun i => decide (visit w 1 i - (s.length : Int) ≤ rankOf (s.erase P) (visit w 1) i)
  have l := (List.perm_cons_erase hp).length_eq
  rw [List.length_cons] at l
  have cc : prefixSize w.reverse s P = (s.erase P).countP (fun i => decide ¬a i = true) := by
    apply List.countP_congr
    intro i hi
    have := reverseRank h List.erase_sublist hi
    have hi' : i ∈ s := List.mem_of_mem_erase hi
    simp only [a,decide_eq_true_eq,(reverseSlots h hi').2]
    omega
  rw [cc]
  change _ + (s.erase P).countP a + 1 = _
  have := List.length_eq_countP_add_countP a (l:=s.erase P)
  omega

theorem eitherTakenIf (fact : PinnedFact) (feas : Feasible w s f) (hP : P ∈ s)
    (budget : - total (fun i => f i - (s.length : Int)) (s.erase P) ≤ 7)
    (take :
       (visit w 1 P - (s.length : Int) < (prefixSize w s P : Int) + 1 ∧
        2 < (prefixSize w s P : Int) + 1 + (f P - s.length)) ∨
       ((prefixSize w s P : Int) + 1 < visit w 1 P - (s.length : Int) ∧
        2 < ((s.length : Int) - prefixSize w s P) + (f P - s.length))) :
    ∃ w', Feasible w' s f ∧ ThreeRounds s w' := by
  rcases take with h|h
  · exact takenIf fact feas hP (by omega) h.2 budget
  · have := (reverseSlots feas hP).2
    have := reversePrefix feas hP
    exact takenIf fact (reverseFeasible feas) hP (by omega) (by omega) budget
#print axioms reverseFeasible
#print axioms reverseRank
#print axioms reversePrefix
#print axioms eitherTakenIf
end Three
