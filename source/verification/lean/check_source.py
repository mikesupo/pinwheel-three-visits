"""Audit regenerated files and coverage without relying on the Lean generation order."""
from pathlib import Path as P
from itertools import permutations
from math import comb
import re
from collections import Counter
import sys
build=P(sys.argv[1])
data=[list(map(int,s.split())) for s in (build/'FactI.txt').read_text().splitlines()]
assert len(data)==40245
byOrder=Counter(tuple(z[1:8]) for z in data if z[0]==7)
assert set(byOrder)==set(permutations(range(1,8)))
assert sum(byOrder.values())==37152
def index(a):
    if not a:return 0
    # Inserting the smallest remaining item varies the fastest.
    return a.index(min(a))+len(a)*index(tuple(x for x in a if x!=min(a)))
leaves={index(a):v for a,v in byOrder.items()}
assert sorted(leaves)==list(range(5040))
pos=0
for j,row in enumerate((build/'Plan7.tsv').read_text().splitlines()):
    n,a,b,c=map(int,row.split())
    assert n==j and pos==a and a<b and sum(leaves[i] for i in range(a,b))==c
    name='B7_%03d'%n
    src=(build/(name+'.lean')).read_text()
    assert src.count('.leaf ')==c and f'theorem {name} : Covered 7 {a} {b} :=' in src
    pos=b
assert pos==5040 and n==75
print('PASS coverage, 76 contiguous blocks, 5040 distinct orders, 37152 records,',pos*comb(13,7),'pairs at width 7')
print('PASS FactI file, 40245 records across widths 1 to 7')
