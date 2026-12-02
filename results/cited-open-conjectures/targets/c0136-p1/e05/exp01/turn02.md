```python
from pathlib import Path
from math import comb
from fractions import Fraction
import tempfile, subprocess, shutil

p = [1]+[0]*66
for j in range(1,67):
    for i in range(j,67):
        p[i] += p[i-j]
# Count ordered submultiset splits before/after genus and stability filtering.
pairs = [0]*24
by_d = {}
for d in range(2,69):
    q = [1]+[0]*66
    for j in range(d-1,67):
        for i in range(j,67):
            q[i] += q[i-j]
    for g in range(2,24):
        m = 3*g-3-(d-1)
        if m < 0:
            continue
        t = sum(q[i]*q[m-i] for r in range(d-1) for i in range(m+1)
                if (r+2+i)%3 == 0 and (r+2+i)//3 <= g)
        pairs[g] += t
        by_d[d] = by_d.get(d,0)+t
print("ordered dimension-compatible splits:", sum(pairs), pairs[23],
      "by leading degree:", sorted(by_d.items())[:8])
for x in ["/sys/fs/cgroup/memory.max","/sys/fs/cgroup/cpu.max","/proc/meminfo"]:
    f=Path(x)
    if f.exists():
        print(x, f.read_text().splitlines()[0])
print("disk",shutil.disk_usage(".").free)
with tempfile.TemporaryDirectory() as td:
    r = subprocess.run(["g++","-O2","-std=c++17","-x","c++","-","-o",td+"/t","-lgmpxx","-lgmp"],
                       input='#include <gmpxx.h>\nint main(){mpz_class x(3);return x==3?0:1;}',
                       text=True,capture_output=True)
    print("gmp compile/link",r.returncode,r.stderr[:400])
print("prior interpreter state", "N" in globals())
```

