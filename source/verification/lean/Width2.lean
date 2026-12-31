import Cover
set_option maxRecDepth 20000
set_option maxHeartbeats 0
namespace Three
def tab2 : List (List Nat × Tree) := [([1,2], .leaf 2 [2,1]),
([2,1], .leaf 2 [2,1])]
theorem tab2_ok : tableOK 2 tab2 = true := by decide +kernel
/-- Fact I at width 2, from its records. -/
theorem factI_2 : ∀ a : List Nat, a.Perm (orders 2) → ∀ B, Adm 2 B → Passes 2 B (cast a) :=
  table_sound tab2_ok
#print axioms factI_2
end Three
