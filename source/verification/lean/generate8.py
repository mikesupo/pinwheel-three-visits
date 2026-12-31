"""S.A.I.L. / Michael S. Moniz / Astra. Generate checked witnesses for the pinned case."""
import itertools, json, math
from pathlib import Path
menu=json.loads(Path('menu8.json').read_text())
def orders(l):
    if not l:return [()]
    return [p[:i]+l[:1]+p[i:] for p in orders(l[1:]) for i in range(len(p)+1)]
def pins(a):return any(a[i]==i+5 for i in range(4))
def witness(a):
    for y in menu:
        assert sorted(y)==list(range(1,9)) and all(y[i]>=i for i in range(8))
        u=[v+i-a[i] for i,v in enumerate(y)]
        t=max([2]+[u[i] for i in range(8) if y[i]>i])
        if t<=9 and all(v<=i+1 for i,v in enumerate(sorted(u)[:t-1])):
            return f'({t},['+','.join(map(str,y))+'])'
    raise ValueError(a)
tails=orders(tuple(range(2,9)))
want={a for a in itertools.permutations(range(1,9)) if pins(a)}
assert len(want)==16296
todo=set(want)
groups=[]
for p in tails:
    cells=[]
    for i in range(8):
        a=p[:i]+(1,)+p[i:]
        if pins(a):
            todo.remove(a)
            cells.append(witness(a))
    groups.append(cells)
assert not todo
blocks=[]; lo=0; z=[]
for j,cells in enumerate(groups):
    if z and (len(z)+len(cells)>340 or j-lo>=180):
        blocks.append((lo,j,z)); z=[];lo=j
    z.extend(cells)
blocks.append((lo,len(tails),z))
assert sum(len(z) for _,_,z in blocks)==len(want)
pre='set_option maxRecDepth 20000\nset_option maxHeartbeats 0\nnamespace Three\n'
names=[]
for n,(lo,hi,z) in enumerate(blocks):
    m=f'Pin8_{n:03}'
    names.append(m)
    Path(m+'.lean').write_text('import Pinned\n'+pre+f'def {m}w : List (Int × List Int) := ['+',\n'.join(z)+']\n'+
        f'theorem {m} : PinRange {lo} {hi} := proveSlice (z := {m}w) (by decide +kernel)\n#print axioms {m}\nend Three\n')
Path('Pins.tsv').write_text(''.join(f'{names[n]}\t{lo}\t{hi}\t{len(z)}\n' for n,(lo,hi,z) in enumerate(blocks)))
out=''.join('import '+m+'\n' for m in names)+pre+'theorem tailLength : tails8.length = 5040 := by decide +kernel\ntheorem pinnedVerified : PinnedFact := by\n  have h0 := Pin8_000\n'
for n,m in enumerate(names[1:],1):out+=f'  have h{n} := h{n-1}.join {m} (by omega) (by omega)\n'
Path('PinnedResult.lean').write_text(out+f'  exact h{len(names)-1}.finish tailLength\n#print axioms pinnedVerified\nend Three\n')
print(len(tails),'tails',len(want),'orders',len(blocks),'blocks')
