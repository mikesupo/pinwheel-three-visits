"""Claude, Return 004: split the width-q table of FactI.txt into blocks of at most CAP records.
usage: python3 -I gen_blocks.py FactI.txt OUTDIR q CAP [block numbers ... | all]
Writes Plan{q}.tsv, Join{q}.lean (all boundaries, blocks as hypotheses), Final{q}.lean and the
requested blocks."""
import pathlib, sys
src, out, q, cap = sys.argv[1], pathlib.Path(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4])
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
    return [tuple(p) for p in ps(list(range(1, n+1)))]
allo = orders(q)
per = {a: 0 for a in allo}
for (a, _, _) in recs: per[a] += 1
blocks, lo, w = [], 0, 0
for i, a in enumerate(allo):
    if w and w + per[a] > cap: blocks.append((lo, i, w)); lo, w = i, 0
    w += per[a]
blocks.append((lo, len(allo), w))
assert sum(b[2] for b in blocks) == len(recs)
(out/f'Plan{q}.tsv').write_text(''.join(f'{n}\t{a}\t{b}\t{c}\n' for n, (a, b, c) in enumerate(blocks)))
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
# the join takes each block as a hypothesis, so it can be checked before any block is built
args = ''.join(f'\n    (b{n} : Covered {q} {a} {b})' for n, (a, b, _) in enumerate(blocks))
chain = ['  have c0 := b0']
for n, (a, b, _) in enumerate(blocks[1:], 1):
    chain.append(f'  have c{n} := c{n-1}.join b{n} (by omega) (by omega)')
(out/f'Join{q}.lean').write_text('\n'.join(['import Blocks', 'set_option maxRecDepth 20000', 'set_option maxHeartbeats 0', 'namespace Three',
    f'theorem len{q} : (perms (orders {q})).length = {len(allo)} := by decide +kernel',
    f'theorem join{q}{args} :\n    LocalFact {q} := by'] + chain +
    [f'  exact c{len(blocks)-1}.all len{q}', f'#print axioms join{q}', 'end Three']) + '\n')
# the last file, built only once every block has been built
names = [f'B{q}_{n:03}' for n in range(len(blocks))]
final = ([f'import Join{q}', 'import Word'] + [f'import {m}' for m in names] + ['namespace Three',
    f'theorem blockFact{q} : LocalFact {q} := join{q}\n    ' + ' '.join(names), f'#print axioms blockFact{q}'])
if q == 7:
    final += ['theorem claimB7 {T : Type} [DecidableEq T] {w s : List T} {f : T → Int} (h : Feasible w s f)',
              "    (win : Window w s 7) : ∃ w', Feasible w' s f ∧ ThreeRounds s w' := claimB7If blockFact7 h win",
              '#print axioms claimB7']
(out/f'Final{q}.lean').write_text('\n'.join(final + ['end Three']) + '\n')
want = sys.argv[5:]
for n in (range(len(blocks)) if want == ['all'] else map(int, want)):
    a, b, c = blocks[n]; used = 0
    trees = ',\n'.join(tree(x, q, ()) for x in allo[a:b])
    assert used == c
    name = f'B{q}_{n:03}'
    (out/f'{name}.lean').write_text('\n'.join(['import Blocks', 'set_option maxRecDepth 20000', 'set_option maxHeartbeats 0', 'namespace Three',
        f'def {name}t : List Tree := [{trees}]',
        f'theorem {name} : Covered {q} {a} {b} := covered_block (trees := {name}t) (by decide +kernel)',
        f'#print axioms {name}', 'end Three']) + '\n')
print(f'width {q}: {len(allo)} orders, {len(recs)} records, {len(blocks)} blocks of at most {cap} records; '
      f'records per order {min(per.values())}..{max(per.values())}')
