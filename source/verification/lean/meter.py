"""Claude, Return 004: run one command, print wall time and peak memory of that child. usage: meter.py LABEL cmd..."""
import os, subprocess, sys, time
t = time.time()
p = subprocess.Popen(sys.argv[2:])
_, status, ru = os.wait4(p.pid, 0)
code = os.waitstatus_to_exitcode(status)
print(f'METER {sys.argv[1]}: exit {code}, wall {time.time()-t:.1f} s, peak RSS {ru.ru_maxrss//1024} MB', flush=True)
sys.exit(code)
