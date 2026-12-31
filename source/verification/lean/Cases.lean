import Word
set_option maxRecDepth 20000
namespace Three
def feasibleB (w s : List Nat) (f : Nat → Int) : Bool :=
  decide s.Nodup && decide (w.length = 3 * s.length) && s.all (fun i => match spots w i with
    | [p, q, r] => decide ((p : Int) + f i ≤ q) && decide ((q : Int) + f i ≤ r)
    | _ => false)
theorem of_feasibleB {w s : List Nat} {f : Nat → Int} (h : feasibleB w s f = true) : Feasible w s f := by
  simp only [feasibleB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  refine ⟨h.1.1, h.1.2, fun i hi => ?_⟩
  have := h.2 i hi
  split at this
  · rename_i p q r e
    rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at this
    exact ⟨p, q, r, e, this.1, this.2⟩
  · exact absurd this (by simp)
def counts (w s : List Nat) : Nat × Nat :=
  (s.countP (fun i => decide (visit w 1 i - (s.length : Int) < rankOf s (visit w 1) i)),
   s.countP (fun i => decide (rankOf s (visit w 1) i < visit w 1 i - (s.length : Int))))
def w_empty_sides : List Nat := [1, 2, 3, 4, 5, 1, 2, 3, 4, 5, 1, 2, 3, 4, 5]
def s_empty_sides : List Nat := [1, 2, 3, 4, 5]
def f_empty_sides (i : Nat) : Int := ([5, 5, 5, 5, 5] : List Int).getD (i-1) 0
theorem ok_empty_sides : Feasible w_empty_sides s_empty_sides f_empty_sides := of_feasibleB (by decide +kernel)
theorem counts_empty_sides : counts w_empty_sides s_empty_sides = (0, 0) := by decide +kernel
theorem rounds_empty_sides : ∃ w', Feasible w' s_empty_sides f_empty_sides ∧ ThreeRounds s_empty_sides w' :=
  claimB6 ok_empty_sides ⟨by decide +kernel, by decide +kernel⟩
#print axioms rounds_empty_sides
def w_below_only : List Nat := [1, 2, 3, 4, 5, 6, 7, 8, 9, 1, 2, 3, 4, 5, 6, 10, 7, 8, 9, 10, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]
def s_below_only : List Nat := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10]
def f_below_only (i : Nat) : Int := ([9, 9, 9, 9, 9, 9, 10, 10, 10, 4] : List Int).getD (i-1) 0
theorem ok_below_only : Feasible w_below_only s_below_only f_below_only := of_feasibleB (by decide +kernel)
theorem counts_below_only : counts w_below_only s_below_only = (6, 0) := by decide +kernel
theorem rounds_below_only : ∃ w', Feasible w' s_below_only f_below_only ∧ ThreeRounds s_below_only w' :=
  claimB6 ok_below_only ⟨by decide +kernel, by decide +kernel⟩
#print axioms rounds_below_only
def w_above_only : List Nat := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 1, 2, 3, 4, 1, 5, 6, 7, 8, 9, 10, 2, 3, 4, 5, 6, 7, 8, 9, 10]
def s_above_only : List Nat := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10]
def f_above_only (i : Nat) : Int := ([4, 10, 10, 10, 9, 9, 9, 9, 9, 9] : List Int).getD (i-1) 0
theorem ok_above_only : Feasible w_above_only s_above_only f_above_only := of_feasibleB (by decide +kernel)
theorem counts_above_only : counts w_above_only s_above_only = (0, 6) := by decide +kernel
theorem rounds_above_only : ∃ w', Feasible w' s_above_only f_above_only ∧ ThreeRounds s_above_only w' :=
  claimB6 ok_above_only ⟨by decide +kernel, by decide +kernel⟩
#print axioms rounds_above_only
def w_both_empty_middle : List Nat := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 1, 2, 3, 4, 5, 6, 12, 1, 7, 8, 9, 10, 11, 12, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
def s_both_empty_middle : List Nat := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
def f_both_empty_middle (i : Nat) : Int := ([7, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 7] : List Int).getD (i-1) 0
theorem ok_both_empty_middle : Feasible w_both_empty_middle s_both_empty_middle f_both_empty_middle := of_feasibleB (by decide +kernel)
theorem counts_both_empty_middle : counts w_both_empty_middle s_both_empty_middle = (6, 6) := by decide +kernel
theorem rounds_both_empty_middle : ∃ w', Feasible w' s_both_empty_middle f_both_empty_middle ∧ ThreeRounds s_both_empty_middle w' :=
  claimB6 ok_both_empty_middle ⟨by decide +kernel, by decide +kernel⟩
#print axioms rounds_both_empty_middle
def w_both_with_middle : List Nat := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 1, 2, 3, 4, 5, 6, 14, 7, 8, 1, 9, 10, 11, 12, 13, 14, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]
def s_both_with_middle : List Nat := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]
def f_both_with_middle (i : Nat) : Int := ([9, 13, 13, 13, 13, 13, 14, 14, 13, 13, 13, 13, 13, 9] : List Int).getD (i-1) 0
theorem ok_both_with_middle : Feasible w_both_with_middle s_both_with_middle f_both_with_middle := of_feasibleB (by decide +kernel)
theorem counts_both_with_middle : counts w_both_with_middle s_both_with_middle = (6, 6) := by decide +kernel
theorem rounds_both_with_middle : ∃ w', Feasible w' s_both_with_middle f_both_with_middle ∧ ThreeRounds s_both_with_middle w' :=
  claimB6 ok_both_with_middle ⟨by decide +kernel, by decide +kernel⟩
#print axioms rounds_both_with_middle
def w_seven_each : List Nat := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 1, 2, 3, 4, 5, 6, 7, 14, 1, 8, 9, 10, 11, 12, 13, 14, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]
def s_seven_each : List Nat := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]
def f_seven_each (i : Nat) : Int := ([8, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 8] : List Int).getD (i-1) 0
theorem ok_seven_each : Feasible w_seven_each s_seven_each f_seven_each := of_feasibleB (by decide +kernel)
theorem counts_seven_each : counts w_seven_each s_seven_each = (7, 7) := by decide +kernel
theorem outside_seven_each : ¬ Window w_seven_each s_seven_each 6 := by
  intro h; exact absurd h.1 (by decide +kernel)
theorem inside_seven_seven_each : Window w_seven_each s_seven_each 7 := ⟨by decide +kernel, by decide +kernel⟩
#print axioms outside_seven_each
def w_no_tasks : List Nat := []
def s_no_tasks : List Nat := []
def f_no_tasks (i : Nat) : Int := ([] : List Int).getD (i-1) 0
theorem ok_no_tasks : Feasible w_no_tasks s_no_tasks f_no_tasks := of_feasibleB (by decide +kernel)
theorem counts_no_tasks : counts w_no_tasks s_no_tasks = (0, 0) := by decide +kernel
theorem rounds_no_tasks : ∃ w', Feasible w' s_no_tasks f_no_tasks ∧ ThreeRounds s_no_tasks w' :=
  claimB6 ok_no_tasks ⟨by decide +kernel, by decide +kernel⟩
#print axioms rounds_no_tasks
end Three
