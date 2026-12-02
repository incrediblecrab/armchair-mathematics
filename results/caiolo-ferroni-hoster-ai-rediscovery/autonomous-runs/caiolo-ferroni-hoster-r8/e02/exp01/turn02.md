```python
from pathlib import Path
import sys, time, pickle
from math import comb
from collections import Counter
import sympy as sp

work = Path("dual_chow_3sum_zo55z6g9").resolve()
sys.path.insert(0,str(work))
import experiment as ex

def separation(h):
    # Positive magnitudes, ordered increasingly. Bound the smallest ratio
    # of consecutive magnitudes using disjoint rational isolating intervals.
    p = sp.Poly.from_list([v*(-1)**i for i,v in enumerate(h)][::-1],ex.x)
    intervals = p.intervals(eps=sp.Rational(1,10**8))
    if len(intervals) != p.degree() or any(m != 1 or lo <= 0 for (lo,hi),m in intervals):
        return None
    brackets = [u for u,m in intervals]
    ratios = [(c/b,d/a) for (a,b),(c,d) in zip(brackets,brackets[1:])]
    return min(u for u,v in ratios),min(v for u,v in ratios)

def gridbin(u,v):
    return int(sp.floor(100000*u)),int(sp.ceiling(100000*v))

rows = {}
configs = [(2,3)] + [(a,r-2-a) for r in (7,8,9) for a in range(1,r-2)
                      if (a,r-2-a)!=(2,3)]
for a,b in configs:
    t0=time.monotonic()
    now=[]
    for dl,dr in ex.cases(a,b):
        h,f=ex.compute(a,b,dl,dr)
        n=(1<<(a+2))-4+comb(b+3,2)-3
        assert f[1]==n-len(dl)-len(dr)
        result=ex.check(h)
        gap=separation(h)
        if result[0]!=result[1]:
            print("CANDIDATE",a,b,dl,dr,h,f,result,flush=True)
            raise SystemExit
        if gap is None:
            print("NOT SIMPLE OR NOT STRICTLY NEGATIVE",a,b,dl,dr,h,result,flush=True)
            raise SystemExit
        rows[a,b,dl,dr]=(h,f,gap)
        now.append((gap,dl,dr))
    best=min(now,key=lambda z:z[0][1])
    certified=all(best[0][1]<q[0][0] for q in now if q is not best)
    print("SPLIT",a,b,"n",n,"representatives",len(now),"labelled",1+n+comb(n,2),
          "simple negative roots",len(h)-1,"closest deletion",best[1:],
          "certified strict optimum",certified,"ratio bracket /100000",gridbin(*best[0]),
          "seconds",round(time.monotonic()-t0,2),flush=True)
    with (work/"rank7to9.pkl").open("wb") as fh: pickle.dump(rows,fh)
for r in (7,8,9):
    sub=[(v[2],k,v) for k,v in rows.items() if k[0]+k[1]+2==r]
    best=min(sub,key=lambda z:z[0][1])
    print("RANK",r,"closest",best[1],"bracket /100000",gridbin(*best[0]),
          "gamma",ex.gamma(best[2][0]),"flat counts",best[2][1],flush=True)
print("TOTAL representatives",len(rows),"by rank",
      Counter(2+a+b for a,b,_,_ in rows),"distinct H",len(set(v[0] for v in rows.values())))
```
