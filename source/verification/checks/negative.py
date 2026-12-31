"""Run from the lean directory after both build stages. Use a real Lean binary path."""
from pathlib import Path
import os, sys, tempfile, subprocess
assert __debug__
env=dict(os.environ, LEAN_PATH=str(Path.cwd()), LEAN_NUM_THREADS='1')
lean=Path(sys.argv[1]).resolve()
s=Path('Pin8_000.lean').read_text()
old,new='(7,[7,1,2,3,4,5,6,8])','(7,[1,2,3,4,5,6,7,8])'
assert s.split(' := [',1)[1].index(old)==len('(3,[8,1,2,3,4,5,6,7]),\n')
cell=s.replace(old,new,1)
s=Path('PinnedResult.lean').read_text()
old='have h17 := h16.join Pin8_017 (by omega) (by omega)'
assert s.count(old)==1
gap=s.replace(old,'have h17 := h16').replace('theorem pinnedVerified','attribute [local irreducible] PinRange\ntheorem pinnedVerified')
with tempfile.TemporaryDirectory() as d:
    for name,src,want in [('BadCell',cell,'is false'),('BadPinned',gap,'type mismatch')]:
        p=Path(d)/(name+'.lean')
        p.write_text(src)
        run=subprocess.run([lean,'-DwarningAsError=true',p],env=env,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        print(run.stdout.replace(d,'<temporary>'))
        assert run.returncode==1 and want in run.stdout
        print('PASS expected rejection',name,'exit',run.returncode)
