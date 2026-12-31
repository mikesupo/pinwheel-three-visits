import Rank
import Width1
import Width2
import Width3
import Width4
import Width5
namespace Three
theorem throughFive : Through 5 := by
  intro q h h'
  have e : q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
  rcases e with e|e|e|e|e <;> subst q
  · exact factI_1
  · exact factI_2
  · exact factI_3
  · exact factI_4
  · exact factI_5

theorem fiveRanks {T : Type} {s : List T} {x v w f r : T → Int}
    (h : Times s x v w f) (win : RankWindow s v r 5) : Scheduled s f :=
  rankSchedule throughFive h win

#print axioms throughFive
#print axioms fiveRanks
end Three
