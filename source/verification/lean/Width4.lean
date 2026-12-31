import Cover
set_option maxRecDepth 20000
set_option maxHeartbeats 0
namespace Three
def tab4 : List (List Nat × Tree) := [([1,2,3,4], .leaf 3 [4,1,2,3]),
([2,1,3,4], .leaf 2 [4,1,2,3]),
([2,3,1,4], .leaf 2 [4,1,2,3]),
([2,3,4,1], .leaf 4 [4,1,2,3]),
([1,3,2,4], .leaf 3 [4,1,2,3]),
([3,1,2,4], .leaf 2 [4,1,2,3]),
([3,2,1,4], .leaf 2 [4,1,2,3]),
([3,2,4,1], .leaf 4 [4,1,2,3]),
([1,3,4,2], .leaf 3 [4,1,2,3]),
([3,1,4,2], .leaf 3 [4,1,2,3]),
([3,4,1,2], .leaf 3 [4,1,2,3]),
([3,4,2,1], .leaf 4 [4,1,2,3]),
([1,2,4,3], .leaf 3 [4,1,2,3]),
([2,1,4,3], .leaf 2 [4,1,2,3]),
([2,4,1,3], .leaf 2 [4,1,2,3]),
([2,4,3,1], .leaf 4 [4,1,2,3]),
([1,4,2,3], .leaf 3 [4,1,2,3]),
([4,1,2,3], .leaf 2 [4,1,2,3]),
([4,2,1,3], .leaf 2 [4,1,2,3]),
([4,2,3,1], .leaf 4 [4,1,2,3]),
([1,4,3,2], .leaf 3 [4,1,2,3]),
([4,1,3,2], .leaf 3 [4,1,2,3]),
([4,3,1,2], .leaf 3 [4,1,2,3]),
([4,3,2,1], .leaf 4 [4,1,2,3])]
theorem tab4_ok : tableOK 4 tab4 = true := by decide +kernel
/-- Fact I at width 4, from its records. -/
theorem factI_4 : ∀ a : List Nat, a.Perm (orders 4) → ∀ B, Adm 4 B → Passes 4 B (cast a) :=
  table_sound tab4_ok
#print axioms factI_4
end Three
