import Cover
set_option maxRecDepth 20000
set_option maxHeartbeats 0
namespace Three
def tab3 : List (List Nat × Tree) := [([1,2,3], .leaf 2 [3,1,2]),
([2,1,3], .leaf 2 [3,1,2]),
([2,3,1], .leaf 2 [3,1,2]),
([1,3,2], .leaf 2 [3,1,2]),
([3,1,2], .leaf 2 [3,1,2]),
([3,2,1], .leaf 2 [3,1,2])]
theorem tab3_ok : tableOK 3 tab3 = true := by decide +kernel
/-- Fact I at width 3, from its records. -/
theorem factI_3 : ∀ a : List Nat, a.Perm (orders 3) → ∀ B, Adm 3 B → Passes 3 B (cast a) :=
  table_sound tab3_ok
#print axioms factI_3
end Three
