"""S.A.I.L. Run after verify_all.py in a clean extraction. Linux, Lean 4.19.0."""
import sys, subprocess, pathlib, os, time, concurrent.futures, re
from pathlib import Path
lean=Path(sys.argv[1]).resolve()/'lean'
jobs=int(sys.argv[2]) if len(sys.argv)>2 else 2
assert 1<=jobs<=4 and __debug__
version=subprocess.check_output([lean,'--version'],text=True)
assert 'version 4.19.0,' in version
print(version,flush=True)
env=dict(os.environ,LEAN_PATH=str(Path.cwd()),LEAN_NUM_THREADS='1')
start=time.monotonic()
def build(m):
    src=Path(m+'.lean').read_text()
    assert not Path(m+'.olean').exists(), 'Use a fresh extension build'
    assert not re.search(r'\b(sorry|axiom|admit|native_decide|unsafe|implemented_by|extern)\b',src), m
    cmd=[sys.executable,'-I','meter.py',m,str(lean),'-DwarningAsError=true','-o',m+'.olean',m+'.lean']
    p=subprocess.run(cmd,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
    print(p.stdout.rstrip(),flush=True)
    assert p.returncode==0 and Path(m+'.olean').exists() and all(w not in p.stdout for w in ('sorryAx','ofReduceBool')),m
names=[]
pos=0
count=0
for j,row in enumerate(Path('Pins.tsv').read_text().splitlines()):
    m,lo,hi,c=row.split()
    assert m==f'Pin8_{j:03}' and int(lo)==pos and int(hi)>pos
    pos=int(hi)
    count+=int(c)
    names.append(m)
assert len(names)==50 and pos==5040 and count==16296
print('PIN PLAN PASS 50 blocks, 5040 tails, 16296 orders',flush=True)
build('Pinned')
with concurrent.futures.ThreadPoolExecutor(jobs) as pool:
    list(pool.map(build,['PivotBound','Lift8']+names))
for m in ['PinnedResult','Scope','Balance','Taken','Reflect','Stay','Middle','ClaimA','TestsA']:
    build(m)
print(f'EXTENSION PASS {time.monotonic()-start:.2f} seconds',flush=True)
