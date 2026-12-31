import Pinned
/- S.A.I.L. | Michael S. Moniz | Astra (ChatGPT) | counting test
   Pin8_000, second stored cell. The identity at the same threshold
   passes all preliminary leafOK checks but has only two releases by 3. -/
namespace Three.Control006
def A : List Int := [5,2,1,3,4,6,7,8]
def good : List Int := [7,1,2,3,4,5,6,8]
def identityY : List Int := [1,2,3,4,5,6,7,8]
def pre (y : List Int) (t : Int) : Bool :=
  decide (y.length = 8) && decide y.Nodup && decide (2 ≤ t) &&
  (List.range 8).all (fun i =>
    decide (1 ≤ at_ y i) && decide (at_ y i ≤ 8) && decide (at_ fixedB i ≤ at_ y i) &&
    (!decide (at_ fixedB i < at_ y i) || decide (at_ y i + at_ fixedB i - at_ A i ≤ t)))
def ready (j : Int) : Nat := (List.range 8).countP (fun i =>
  decide (at_ identityY i + at_ fixedB i - at_ A i ≤ j))
theorem guardAndCount :
    pinned [5,2,1,3,4,6,7,8] = true ∧
    leafOK 8 0 A fixedB good 7 = true ∧
    pre identityY 7 = true ∧ ready 1 ≥ 1 ∧ ready 2 ≥ 2 ∧ ready 3 = 2 ∧
    leafOK 8 0 A fixedB identityY 7 = false := by decide +kernel
#print axioms guardAndCount
end Three.Control006
