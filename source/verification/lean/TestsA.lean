import ClaimA
namespace Three
set_option maxRecDepth 20000
theorem nineBudget : -total (fun i => gaps9 i - (tasks9.length : Int)) (tasks9.erase 1) = 7 := by decide +kernel
theorem nineCheck : prefixSize input9 tasks9 1 = 7 ∧ prefixSize input9.reverse tasks9 1 = 1 ∧ ¬ Window input9 tasks9 7 := by
  exact ⟨by decide +kernel,by decide +kernel,example9.2.1⟩
theorem nineForward : ∃ w', Feasible w' tasks9 gaps9 ∧ ThreeRounds tasks9 w' :=
  takenIf pinnedVerified example9.1 (P:=1) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem nineReflected : ∃ w', Feasible w' tasks9 gaps9 ∧ ThreeRounds tasks9 w' :=
  eitherTakenIf pinnedVerified (reverseFeasible example9.1) (P:=1) (by decide +kernel) (by decide +kernel) (Or.inr ⟨by decide +kernel,by decide +kernel⟩)
#print axioms nineForward
#print axioms nineReflected
def input_noLeft : List Nat := [1, 1, 3, 2, 4, 2, 4, 2, 1, 3, 3, 4]
def tasks_noLeft : List Nat := [1, 2, 3, 4]
def gaps_noLeft (i : Nat) : Int := ([1, 2, 1, 2] : List Int).getD (i-1) 0
theorem test_noLeft : ∃ w', Feasible w' tasks_noLeft gaps_noLeft ∧ ThreeRounds tasks_noLeft w' :=
  stayAtP (w:=input_noLeft) (P:=1) (of_feasibleB (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms test_noLeft
def input_aligned : List Nat := [4, 3, 2, 2, 1, 1, 2, 3, 1, 4, 4, 3]
def tasks_aligned : List Nat := [1, 2, 3, 4]
def gaps_aligned (i : Nat) : Int := ([1, 1, 4, 1] : List Int).getD (i-1) 0
theorem test_aligned : ∃ w', Feasible w' tasks_aligned gaps_aligned ∧ ThreeRounds tasks_aligned w' :=
  stayAtP (w:=input_aligned) (P:=1) (of_feasibleB (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms test_aligned
def input_both : List Nat := [2, 1, 2, 3, 1, 3, 4, 3, 1, 4, 4, 2]
def tasks_both : List Nat := [1, 2, 3, 4]
def gaps_both (i : Nat) : Int := ([3, 2, 2, 1] : List Int).getD (i-1) 0
theorem test_both : ∃ w', Feasible w' tasks_both gaps_both ∧ ThreeRounds tasks_both w' :=
  stayAtP (w:=input_both) (P:=1) (of_feasibleB (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms test_both
def input_unchanged : List Nat := [1, 3, 2, 1, 3, 2, 3, 4, 4, 2, 4, 1]
def tasks_unchanged : List Nat := [1, 2, 3, 4]
def gaps_unchanged (i : Nat) : Int := ([3, 3, 2, 1] : List Int).getD (i-1) 0
theorem test_unchanged : ∃ w', Feasible w' tasks_unchanged gaps_unchanged ∧ ThreeRounds tasks_unchanged w' :=
  stayAtP (w:=input_unchanged) (P:=1) (of_feasibleB (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms test_unchanged
end Three
