import Final7
import Slots
import Cases
/- S.A.I.L. • Michael S. Moniz • Astra • 30 Dec 2026 -/
namespace Three
variable {T : Type} [DecidableEq T] {w s : List T} {f : T → Int}

/-- No rank assumption is needed for at most eight tasks. -/
theorem upToEight (h : Feasible w s f) (pos : ∀ i ∈ s, 1 ≤ f i)
    (small : s.length ≤ 8) : ∃ w', Feasible w' s f ∧ ThreeRounds s w' := by
  obtain ⟨l,r⟩ := atMostPred h pos
  exact claimB7 h ⟨by omega,by omega⟩

/-- Necessary conditions on every feasible witness to a counterexample. -/
theorem necessary (h : Feasible w s f) (pos : ∀ i ∈ s, 1 ≤ f i)
    (no : ¬ ∃ w', Feasible w' s f ∧ ThreeRounds s w') :
    9 ≤ s.length ∧
    (8 ≤ s.countP (fun i => decide (visit w 1 i - (s.length : Int) < rankOf s (visit w 1) i)) ∨
     8 ≤ s.countP (fun i => decide (rankOf s (visit w 1) i < visit w 1 i - (s.length : Int)))) := by
  have hs : ¬ s.length ≤ 8 := fun small => no (upToEight h pos small)
  have hn : ¬ Window w s 7 := fun win => no (claimB7 h win)
  unfold Window at hn
  omega

/-- The same width-7 witness that fails the width-6 hypothesis now has the conclusion. -/
theorem rounds_seven_each :
    ∃ w', Feasible w' s_seven_each f_seven_each ∧ ThreeRounds s_seven_each w' :=
  claimB7 ok_seven_each inside_seven_seven_each

#print Feasible
#print Window
#print ThreeRounds
#check claimB7
#check upToEight
#check necessary
#print axioms claimB7
#print axioms upToEight
#print axioms necessary
#print axioms rounds_seven_each
end Three
