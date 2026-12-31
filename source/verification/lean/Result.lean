import SixRanks
import Indexed
/- S.A.I.L. • Michael S. Moniz • 30 December 2026.
   Time triples, in order of increasing second time. No deletion bound. -/
namespace Three
variable {T : Type} {s : List T} {x v w f : T → Int}

theorem rankSix (h : Times s x v w f) (test : IndexWindow s v 6) : Scheduled s f :=
  byIndex throughSix h test

theorem rankSevenIf (last : LocalFact 7) (h : Times s x v w f)
    (test : IndexWindow s v 7) : Scheduled s f := by
  apply byIndex _ h test
  intro q hp hq
  by_cases e : q = 7
  · subst q; exact last
  · exact throughSix q hp (by omega)

#print Times
#print IndexWindow
#print deviation
#print Scheduled
#print LocalFact
#check rankSix
#check rankSevenIf
#print axioms rankSix
#print axioms rankSevenIf
end Three
