import ClaimA
/- S.A.I.L. • Michael S. Moniz • Astra (ChatGPT) • boundary test
   The distinguished task has difference -5. Another may have -6. -/
namespace Three.Exchange007
set_option maxRecDepth 20000
def w : List Nat := [1,5,4,7,6,2,8,3,1,2,3,4,5,6,7,8,9,2,3,1,4,9,6,5,8,7,9]
def f (i : Nat) : Int := ([8,4,3,9,11,9,11,9,5] : List Int).getD (i-1) 0
def grp : List Nat := [1,2,3,4,5,6,7,8]
def a (i : Nat) := visit w 0 i
def b (i : Nat) := visit w 1 i - (tasks9.length : Int)
def ans : List Nat := [1,5,4,7,6,2,8,3,9,1,2,3,4,5,6,7,8,9,2,3,1,4,9,6,5,8,7]

theorem inputOK : Feasible w tasks9 f := of_feasibleB (by decide +kernel)

theorem checkBoundary :
    tasks9 = grp ++ [9] ∧ tasks9.all (fun i => decide (1 ≤ f i)) = true ∧
    total (fun i => (tasks9.length : Int) - f i) (tasks9.erase 2) = 7 ∧
    prefixSize w tasks9 2 + 1 = 8 ∧ b 2 < 8 ∧ 2 < 8 + (f 2 - 9) ∧
    grp.map a = [1,6,8,3,2,5,4,7] ∧ grp.map b = [0,1,2,3,4,5,6,7] ∧
    grp.map (fun i => b i - a i) = [-1,-5,-6,0,2,0,2,0] ∧
    b 2 - a 2 = -5 ∧ b 3 - a 3 = -6 ∧
    (grp.map (fun i => b i - a i)).min? = some (-6) := by decide +kernel

theorem outputOK : Feasible ans tasks9 f ∧ ThreeRounds tasks9 ans := by
  exact ⟨of_feasibleB (by decide +kernel),[1,5,4,7,6,2,8,3,9],[1,2,3,4,5,6,7,8,9],
    [2,3,1,4,9,6,5,8,7],by decide +kernel,by decide +kernel,by decide +kernel,rfl⟩
theorem byClaimA : ∃ v, Feasible v tasks9 f ∧ ThreeRounds tasks9 v :=
  claimA7 inputOK (P:=2) (by decide +kernel) (by decide +kernel)
#print axioms checkBoundary
#print axioms inputOK
#print axioms outputOK
#print axioms byClaimA
end Three.Exchange007
