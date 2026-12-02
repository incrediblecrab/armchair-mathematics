```python
from math import comb
from fractions import Fraction
from pathlib import Path
from tempfile import mkdtemp
from shutil import which, disk_usage
import subprocess, ctypes.util, os

# Size the exact DVV computation, counting distinct separating summands
# after pinning the largest labeled mark and grouping repeated exponents.
def partitions(w, lo=1):
    if not w:
        yield ()
    for i in range(lo, w+1):
        for r in partitions(w-i, i):
            yield (i,)+r

P = [0]*73
P[0] = 1
for d in range(1,73):
    for w in range(d,73):
        P[w] += P[w-d]
assert P[72] == 5392783
print("target rows", P[72], "reduced rows through genus 25",
      sum(P[3*g-3] for g in range(2,26)), flush=True)

# For fixed smallest and largest parts a,b, the free multiset consists of
# parts in [a,b]. Its two colors represent the two sides of a DVV split.
# The genus condition is w_left+r+2 == 0 mod 3, 0 <= r <= a-1.
def split_cost(W):
    cand = good = 0
    for a in range(1,W//2+1):
        f = [[0]*3 for _ in range(W-2*a+1)]
        f[0][0] = 1
        for b in range(a,W-a+1):
            for side in (0,1):
                for w in range(b,len(f)):
                    for t in range(3):
                        f[w][t] += f[w-b][(t-side*b)%3]
            v = f[W-a-b]
            cand += sum(v)
            good += sum(v[(-2-r)%3] for r in range(a))
    return cand,good
print("separating multiplicity vectors / valid genus-split products",
      [(w,split_cost(w)) for w in (48,60,69,72)], flush=True)

# Verify the exact fixed-denominator strategy for the hot product:
# X_g=T_{2g} I, so each connected separating product contributes
# (T_{2g}/(T_{2h}T_{2(g-h)})) X_h X_{g-h}, with integer multiplier.
pr = (2,3,5,7,11,13,17,19,23,29,31,37,41,43,47)
def T(g):
    v = 1
    for p in pr:
        q = 2*g//(p-1)
        while q:
            v *= p**q
            q //= p
    return v
for g in range(26):
    for h in range(g+1):
        assert T(g)%(T(h)*T(g-h)) == 0
print("T50 =",T(25),flush=True)

# Probe only the arithmetic toolchain and resource limits needed for the scan.
work = Path(mkdtemp(prefix="dvv25-"))
src = work/"probe.cc"
src.write_text(r'''
#include <gmpxx.h>
#include <iostream>
int main(){ mpz_class t=5; std::cout << (t*t) << "\n"; }
''')
cmd = [which("g++"),"-O3",str(src),"-lgmpxx","-lgmp","-o",str(work/"probe")]
b = subprocess.run(cmd,capture_output=True,text=True)
print("GMP compile",b.returncode,b.stderr[:400],
      "libraries",ctypes.util.find_library("gmp"),flush=True)
if not b.returncode:
    print("GMP run",subprocess.check_output([str(work/"probe")],text=True).strip())
(work/"marker").write_text("genus 25 DVV\n")
print("private work path",str(work),"disk available MiB",
      disk_usage(work).free//2**20,flush=True)
for nm in ("memory.max","cpu.max"):
    p = Path("/sys/fs/cgroup")/nm
    if p.is_file():
        print(nm,p.read_text().strip())
```
