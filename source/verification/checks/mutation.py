"""Execute in extracted 006. Disabling counting must be caught by the revised tests."""
from pathlib import Path
import subprocess,sys,tempfile
assert __debug__
line='    return all(sum(v<=j for v in u)>=j for j in range(1,t))'
with tempfile.TemporaryDirectory() as d:
    for label,path in [('original',Path('check_pins.py')),('revised',Path(__file__).with_name('check_pins.py'))]:
        s=path.read_text()
        assert s.count(line)==1
        p=Path(d)/(label+'.py')
        p.write_text(s.replace(line,'    return True'))
        r=subprocess.run([sys.executable,'-I',p],capture_output=True,text=True)
        print(label,'counting disabled, exit',r.returncode)
        if label=='original':
            assert r.returncode==0
            print('Original controls did not catch this change.')
        else:
            print(r.stderr.replace(d,'<temporary>'))
            assert r.returncode==1 and 'assert accepted==' in r.stderr and '[-4, 1, 4, 4, 5, 5, 6, 7], 3' in r.stderr
            print('PASS revised control catches skipped counting.')
