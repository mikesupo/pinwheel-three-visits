"""Derive and verify a nine-task witness for the minimum distinction."""
import itertools
assert __debug__
T=list(range(1,10))
S=T[:8]
for a in itertools.permutations(S):
    d=[j-x for j,x in enumerate(a)]
    if -5 not in d or min(d)>=-5: continue
    last=sorted(S,key=lambda k:k-1+d[k-1])
    if all(k-1+d[k-1]<=z for k,z in zip(last,[0,1,2,3,5,6,7,8])): break
else: raise AssertionError
P=1+d.index(-5)
w=sorted(S,key=lambda k:a[k-1])+S+[9]+last[:4]+[9]+last[4:]+[9]
d+=[-4]
f={k:9+d[k-1] for k in T}
def check(w):
    assert len(w)==27
    for k in T:
        p,q,r=[j for j,x in enumerate(w,1) if x==k]
        assert min(q-p,r-q)>=f[k]>=1
check(w)
b={k:[j for j,x in enumerate(w,1) if x==k][1]-9 for k in T}
assert all(b[k]==k-1 for k in S)
assert sum(9-f[k] for k in T if k!=P)==7
h=1+sum(b[k]<=j for j,k in enumerate([k for k in T if k!=P],1))
assert h==8 and b[P]<h and h+f[P]-9>2
print('input',w,'requirements',list(f.values()),'P',P,'h',h)
print('A',a,'B',[b[k] for k in S],'B-A',d[:8])
for middle in itertools.permutations(T):
    y={k:middle.index(k)+1 for k in T}
    first=sorted(T,key=lambda k:y[k]-(f[k]-9))
    third=sorted(T,key=lambda k:y[k]+f[k]-9)
    if all(y[k]-first.index(k)-1>=f[k]-9 and third.index(k)+1-y[k]>=f[k]-9 for k in T):
        out=first+list(middle)+third
        check(out)
        print('rounds',out)
        break
else:raise AssertionError
