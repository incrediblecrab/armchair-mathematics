```python
from pathlib import Path
from itertools import combinations
from functools import lru_cache
from collections import Counter
from math import gcd,lcm
import pickle, sys, time

work=Path("/home/runner/work/_temp/w/eight_point_ygs061nr")
sys.path.insert(0,str(work))
import eight as e
with (work/"atlas.pkl").open("rb") as f:
    atlas=pickle.load(f)

@lru_cache(None)
def units(n):
    return tuple(i for i in range(1,n) if gcd(i,n)==1)

def trans(n,D):
    A=tuple(sorted(D))
    return min(tuple((x-A[j])%n for x in A[j:]+A[:j]) for j in range(8))

def orbit(n,D):
    return {trans(n,tuple((u*x)%n for x in D)) for u in units(n)}

start=time.monotonic()
passed=set()
cache={}
summary=[]
for T,planes,lines,_ in atlas:
    points=set()
    for line in lines:
        for P in planes:
            points.update(e.point_cuts(line,P))
    cnt=Counter()
    F=e.forms(T)
    m=T[0] or 1
    for q,O in points:
        n=lcm(q,m)
        A=tuple((e.dot(a,O)*(n//q)+c*(n//m))%n for a,c in F)
        s=n//m if T[0] else O[0]*(n//q)
        if len(set(A))<8 or 2*s%n==0:
            cnt["invalid"]+=1
            continue
        g=gcd(n,*A,s)
        n//=g
        D=trans(n,tuple(x//g for x in A))
        key=(n,D)
        if key not in cache:
            status,J=e.screen(n,D,s//g)
            # Once valid, "overlap" is equivalent to there being only one
            # pair of opposite large shifts, both with overlap exactly five.
            orb=orbit(n,D)
            for d in orb: cache[n,d]=status
            if J: passed.add((n,min(orb)))
        cnt[cache[key]]+=1
    summary.append((T,dict(cnt)))
    print(T,"points",len(points),dict(cnt),"cumulative passing affine classes",len(passed),
          "elapsed",round(time.monotonic()-start,1),flush=True)

with (work/"points.pkl").open("wb") as f:
    pickle.dump((sorted(passed),summary),f)
print("distinct passing point models by modulus",sorted(Counter(n for n,D in passed).items()))
```
