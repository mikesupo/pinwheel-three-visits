import FiveRanks
import B6x00
import B6x01
import B6x02
import B6x03
import B6x04
import B6x05
import B6x06
import B6x07
import B6x08
import B6x09
import B6x10
import B6x11
import B6x12
set_option maxRecDepth 20000
set_option maxHeartbeats 0
namespace Three
def table6 : List (List Nat × Tree) := B6x00 ++ B6x01 ++ B6x02 ++ B6x03 ++ B6x04 ++ B6x05 ++ B6x06 ++ B6x07 ++ B6x08 ++ B6x09 ++ B6x10 ++ B6x11 ++ B6x12
theorem orders6 : table6.map Prod.fst = perms (orders 6) := by decide +kernel
theorem all6 : tableOK 6 table6 = true := by
  unfold tableOK
  rw [Bool.and_eq_true,decide_eq_true_eq]
  refine ⟨orders6,?_⟩
  unfold table6
  simp only [List.all_append, B6x00_ok, B6x01_ok, B6x02_ok, B6x03_ok, B6x04_ok, B6x05_ok, B6x06_ok, B6x07_ok, B6x08_ok, B6x09_ok, B6x10_ok, B6x11_ok, B6x12_ok, Bool.and_true]

theorem factI_6 : LocalFact 6 := table_sound all6

theorem throughSix : Through 6 := by
  intro q h h'
  by_cases e : q = 6
  · subst q; exact factI_6
  · exact throughFive q h (by omega)

theorem sixRanks {T : Type} {s : List T} {x v w f r : T → Int}
    (h : Times s x v w f) (win : RankWindow s v r 6) : Scheduled s f :=
  rankSchedule throughSix h win

theorem sevenFromLast (last : LocalFact 7) {T : Type} {s : List T} {x v w f r : T → Int}
    (h : Times s x v w f) (win : RankWindow s v r 7) : Scheduled s f := by
  apply rankSchedule _ h win
  intro q hq h7
  by_cases e : q = 7
  · subst q; exact last
  · exact throughSix q hq (by omega)
#print axioms orders6
#print axioms factI_6
#print axioms sixRanks
#print axioms sevenFromLast
end Three
