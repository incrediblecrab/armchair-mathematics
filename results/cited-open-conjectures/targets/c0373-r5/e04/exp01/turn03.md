```python
from pathlib import Path
import subprocess, time, sys

work = Path("lis_toda_g5uaoyku").resolve()
src = (work / "t.cpp").read_text()
before = """old.swap(q);q.resize(m-1);h.resize(m-1);
        for(int i=1;i<m;i++){q[i-1]=e.sub(e.mont(fk,b[i]),old[i]);h[i-1]=H[i];}"""
after = """for(int i=1;i<m;i++)b[i-1]=e.sub(e.mont(fk,b[i]),old[i]);
        b.resize(m-1);old.swap(q);q.swap(b);h.assign(H.begin()+1,H.end());"""
assert src.count(before) == 1
(work / "t.cpp").write_text(src.replace(before, after))
subprocess.run(["g++", "-O3", "-march=native", "-std=c++17", "-shared", "-fPIC",
                str(work/"t.cpp"), "-o", str(work/"t.so")], check=True)
sys.path.insert(0, str(work))
import driver as d
import numpy as np
from itertools import permutations
from bisect import bisect_left

def lis(a):
    t = []
    for x in a:
        i = bisect_left(t,x)
        if i == len(t): t.append(x)
        else: t[i] = x
    return len(t)

p, r = d.prime_after((1 << 30)+1)
for n in (7,8):
    a = np.zeros((1,n+1),np.uint32)
    assert d.fn(n,n,p,r,1,np.array([n],np.int32),a) == 0
    direct = [0]*(n+1)
    for perm in permutations(range(n)):
        direct[lis(perm)] += 1
    assert a[0].tolist() == direct
print("permutation cross-check passed", flush=True)
start = time.monotonic()
d.go([729,1024],85)
d.go([2048],min(65,max(2,175-(time.monotonic()-start))))
d.go([4096],min(125,max(2,260-(time.monotonic()-start))))
```
