# Claude, Return 003: turn FactI.txt records into trees for Cover.lean.
# usage: python3 -I gen_tables.py FactI.txt OUT.lean q [first] [count]
import sys, itertools
src, out, q = sys.argv[1], sys.argv[2], int(sys.argv[3])
recs = {}
for line in open(src):
    v = [int(x) for x in line.split()]
    if v[0] != q: continue
    A = tuple(v[1:1+q]); k = v[1+q]; H = v[2+q:2+2*q]; t = v[2+2*q]; Y = v[3+2*q:3+3*q]
    key = (A, k, tuple(H[k:])); assert key not in recs
    recs[key] = (t, Y)
def orders(n):            # same order as Three.perms
    def ps(l):
        if not l: return [[]]
        return [p[:i]+[l[0]]+p[i:] for p in ps(l[1:]) for i in range(len(p)+1)]
    return ps(list(range(1, n+1)))
def lst(l): return '[' + ','.join(str(x) if x >= 0 else f'({x})' for x in l) + ']'
used = 0
def tree(A, k, suf):
    global used
    if (A, k, suf) in recs:
        used += 1; t, Y = recs[(A, k, suf)]
        return f'.leaf {t} {lst(Y)}'
    assert k > 0, (A, suf)
    top = suf[0]-1 if suf else q-1
    return '.node [' + ','.join(tree(A, k-1, (x,)+suf) for x in range(k-q, top+1)) + ']'
allo = orders(q)
first = int(sys.argv[4]) if len(sys.argv) > 4 else 0
count = int(sys.argv[5]) if len(sys.argv) > 5 else len(allo)
pick = allo[first:first+count]
full = len(pick) == len(allo)
o = ['import Cover', 'set_option maxRecDepth 20000', 'set_option maxHeartbeats 0', 'namespace Three']
if full:
    o.append(f'def tab{q} : List (List Nat × Tree) := [' + ',\n'.join(f'({lst(a)}, {tree(tuple(a), q, ())})' for a in pick) + ']')
    o.append(f'theorem tab{q}_ok : tableOK {q} tab{q} = true := by decide +kernel')
    o.append(f'/-- Fact I at width {q}, from its records. -/')
    o.append(f'theorem factI_{q} : ∀ a : List Nat, a.Perm (orders {q}) → ∀ B, Adm {q} B → Passes {q} B (cast a) :=\n  table_sound tab{q}_ok')
    o.append(f'#print axioms factI_{q}')
    assert used == len(recs)
else:
    for n, a in enumerate(pick):
        o.append(f'theorem one{n} : check {q} (cast {lst(a)}) {q} [] ({tree(tuple(a), q, ())}) = true := by decide +kernel')
    o.append('#print axioms one0')
o.append('end Three')
open(out, 'w').write('\n'.join(o) + '\n')
print(f'width {q}: {len(pick)} orders, {used} records -> {out}')
