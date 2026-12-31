import Cover
set_option maxRecDepth 20000
set_option maxHeartbeats 0
namespace Three
def tab1 : List (List Nat × Tree) := [([1], .leaf 2 [1])]
theorem tab1_ok : tableOK 1 tab1 = true := by decide +kernel
/-- Fact I at width 1, from its records. -/
theorem factI_1 : ∀ a : List Nat, a.Perm (orders 1) → ∀ B, Adm 1 B → Passes 1 B (cast a) :=
  table_sound tab1_ok
#print axioms factI_1
end Three
