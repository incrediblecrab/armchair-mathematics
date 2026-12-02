```python
from pathlib import Path
import sys
sys.path.insert(0, str(next(Path.cwd().glob("dual_cones_*/cones.py")).parent))
import cones as C

for e in (1, 2, 4):
    for seed in ("AG", "point"):
        C.search(seed, e)

from fractions import Fraction
from time import monotonic
for e in (1, 2, 4, 8):
    for seed in ("AG", "point"):
        start = monotonic()
        failures = [0]*4
        worst = [None]*4
        witness = [None]*4
        for r,w,p in C.families(seed,e):
            for k in range(5,r+1):
                dg = [C.digits(v) for v in C.gamma(p,k)]
                deg = [len(row)-1 for row in dg]
                for hidx,h in enumerate((0,1,2,4)):
                    g = [row[-1] for row in dg] if h == 0 else C.evaluate(dg,h)
                    for i in range(1,len(g)-1):
                        if not h and 2*deg[i] > deg[i-1]+deg[i+1]:
                            continue
                        a,b = g[i]**2, g[i-1]*g[i+1]
                        failures[hidx] += a <= 4*b
                        old = worst[hidx]
                        if old is None or a*old[1] < old[0]*b:
                            worst[hidx] = a,b
                            witness[hidx] = (w,k,i)
        print("Kurtz probe",seed,e,"failed triples at infinity,2,4,16",failures,
              "floor(1000*minratio)",[1000*a//b for a,b in worst],
              "worst at 2",witness[1],"seconds",round(monotonic()-start,1), flush=True)
```
