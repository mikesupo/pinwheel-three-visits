"""S.A.I.L. / Astra. Rebuild from source in a clean directory. Lean 4.19.0 only."""
import sys, subprocess, pathlib, os, time, concurrent.futures, re
from pathlib import Path
lean=Path(sys.argv[1]).resolve()/'lean'
jobs=int(sys.argv[2]) if len(sys.argv)>2 else 2
assert 1<=jobs<=4
version=subprocess.check_output([lean,'--version'],text=True)
assert 'version 4.19.0,' in version
print(version,flush=True)
assert not list(Path('.').glob('*.olean')), 'Use a clean directory'
env=dict(os.environ,LEAN_PATH=str(Path.cwd()),LEAN_NUM_THREADS='1')
start=time.monotonic()
def build(m):
    src=Path(m+'.lean').read_text()
    assert not re.search(r'\b(sorry|axiom|admit|native_decide|unsafe|implemented_by|extern)\b',src), m
    cmd=[sys.executable,'-I','meter.py',m,str(lean),'-DwarningAsError=true','-o',m+'.olean',m+'.lean']
    p=subprocess.run(cmd,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
    print(p.stdout.rstrip(),flush=True)
    assert p.returncode==0 and Path(m+'.olean').exists() and all(w not in p.stdout for w in ('sorryAx','ofReduceBool')),m
def many(names):
    with concurrent.futures.ThreadPoolExecutor(jobs) as pool: list(pool.map(build,names))
for m in ['Three','Join','Assembly','Cover']:build(m)
many(['Width5','Width4','Width3','Width2','Width1','Repair']+[f'B6x{i:02}' for i in range(13)])
build('Rank')
many(['Indexed','FiveRanks'])
build('SixRanks')
many(['Word','Blocks','Result'])
print('BASE PASS %.2f seconds'%(time.monotonic()-start),flush=True)
ts=time.monotonic()
plan=[list(map(int,x.split())) for x in Path('Plan7.tsv').read_text().splitlines()]
assert len(plan)==76 and sum(t[3] for t in plan)==37152 and plan[0][1]==0 and plan[-1][2]==5040
assert all(t[0]==i and t[1]<t[2] and (not i or plan[i-1][2]==t[1]) for i,t in enumerate(plan))
build('Join7')
many([f'B7_{i:03}' for i in range(len(plan))])
build('Final7')
print('WIDTH SEVEN PASS %.2f seconds'%(time.monotonic()-ts),flush=True)
build('Slots')
build('Cases')
build('Example9')
build('Boundary')
print('CLEAN BUILD PASS %.2f seconds'%(time.monotonic()-start),flush=True)
