import Cases
/- S.A.I.L. • Michael S. Moniz • Astra. Seven Units v0.1 §6.
   Labels P,A,B,C,D,E,F,G,R represented by 1,...,9. -/
namespace Three
def tasks9 : List Nat := [1, 2, 3, 4, 5, 6, 7, 8, 9]
def input9 : List Nat := [2, 3, 4, 5, 1, 6, 7, 8, 1, 2, 3, 4, 5, 6, 7, 8, 9, 1, 2, 3, 4, 9, 5, 6, 7, 8, 9]
def gaps9 (i : Nat) : Int := ([4,9,9,9,9,8,8,8,5] : List Int).getD (i-1) 0
def solution9 : List Nat := [2, 3, 4, 5, 6, 7, 8, 9, 1, 2, 3, 4, 5, 6, 7, 8, 1, 9, 2, 3, 1, 4, 5, 6, 7, 9, 8]

theorem example9 :
    Feasible input9 tasks9 gaps9 ∧ ¬ Window input9 tasks9 7 ∧
    Feasible solution9 tasks9 gaps9 ∧ ThreeRounds tasks9 solution9 := by
  refine ⟨of_feasibleB (by decide +kernel),?_,of_feasibleB (by decide +kernel),?_⟩
  · intro h
    exact absurd h.1 (by decide +kernel)
  · exact ⟨[2, 3, 4, 5, 6, 7, 8, 9, 1],[2, 3, 4, 5, 6, 7, 8, 1, 9],[2, 3, 1, 4, 5, 6, 7, 9, 8],
      by decide +kernel, by decide +kernel, by decide +kernel, rfl⟩
#print axioms example9
end Three
