"""Claude, Return 004: concrete words for the edge cases, to show the hypotheses can be met.
usage: python3 -I gen_cases.py OUT.lean"""
import sys
def word(b):
    """b[i] = adjusted second visit of task i (slots from 1). Fill the other slots."""
    n = len(b); y = [n + v for v in b]
    free = sorted(set(range(1, 3*n+1)) - set(y))
    xs, zs = free[:n], free[n:]
    assert all(xs[i] < y[i] < zs[i] for i in range(n))
    w = [None]*(3*n)
    for i in range(n):
        for p in (xs[i], y[i], zs[i]): w[p-1] = i + 1
    f = [min(y[i]-xs[i], zs[i]-y[i]) for i in range(n)]
    return w, f
def offsets(below, middle, above):
    return [i for i in range(below)] + [below+i+1 for i in range(middle)] + [below+middle+i+2 for i in range(above)]
cases = {'empty_sides': (0, 5, 0), 'below_only': (6, 4, 0), 'above_only': (0, 4, 6),
         'both_empty_middle': (6, 0, 6), 'both_with_middle': (6, 2, 6), 'seven_each': (7, 0, 7), 'no_tasks': (0, 0, 0)}
out = ['import Word', 'set_option maxRecDepth 20000', 'namespace Three',
'def feasibleB (w s : List Nat) (f : Nat → Int) : Bool :=',
'  decide s.Nodup && decide (w.length = 3 * s.length) && s.all (fun i => match spots w i with',
'    | [p, q, r] => decide ((p : Int) + f i ≤ q) && decide ((q : Int) + f i ≤ r)',
'    | _ => false)',
'theorem of_feasibleB {w s : List Nat} {f : Nat → Int} (h : feasibleB w s f = true) : Feasible w s f := by',
'  simp only [feasibleB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h',
'  refine ⟨h.1.1, h.1.2, fun i hi => ?_⟩',
'  have := h.2 i hi',
'  split at this',
'  · rename_i p q r e',
'    rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at this',
'    exact ⟨p, q, r, e, this.1, this.2⟩',
'  · exact absurd this (by simp)',
'def counts (w s : List Nat) : Nat × Nat :=',
'  (s.countP (fun i => decide (visit w 1 i - (s.length : Int) < rankOf s (visit w 1) i)),',
'   s.countP (fun i => decide (rankOf s (visit w 1) i < visit w 1 i - (s.length : Int))))']
for name, (lo, mid, hi) in cases.items():
    w, f = word(offsets(lo, mid, hi)); n = lo + mid + hi
    out += [f'def w_{name} : List Nat := {w}', f'def s_{name} : List Nat := {list(range(1, n+1))}',
            f'def f_{name} (i : Nat) : Int := ({f} : List Int).getD (i-1) 0',
            f'theorem ok_{name} : Feasible w_{name} s_{name} f_{name} := of_feasibleB (by decide +kernel)',
            f'theorem counts_{name} : counts w_{name} s_{name} = ({lo}, {hi}) := by decide +kernel']
    if max(lo, hi) <= 6:
        out.append(f'theorem rounds_{name} : ∃ w\', Feasible w\' s_{name} f_{name} ∧ ThreeRounds s_{name} w\' :=\n'
                   f'  claimB6 ok_{name} ⟨by decide +kernel, by decide +kernel⟩')
    else:
        out.append(f'theorem outside_{name} : ¬ Window w_{name} s_{name} 6 := by\n'
                   f'  intro h; exact absurd h.1 (by decide +kernel)')
        out.append(f'theorem inside_seven_{name} : Window w_{name} s_{name} 7 := ⟨by decide +kernel, by decide +kernel⟩')
    out.append(f'#print axioms ' + (f'rounds_{name}' if max(lo, hi) <= 6 else f'outside_{name}'))
out.append('end Three')
open(sys.argv[1], 'w').write('\n'.join(out) + '\n')
for name, c in cases.items(): print(name, 'below/middle/above', c)
