```python
from pathlib import Path
import sys
sys.path.insert(0, str(Path.cwd()))
from fiber_exp_v2 import *

T=((0,2),(0,3),(0,5),(3,5))
U,B,bra,P,S,systems=info(T)
V,bad,nums=hb(T,U,B,systems)
ar=arcdata(T,B)
rows=realize(T,U,V,bad,ar)
out,cnt,fail=assess(T,B,V,ar,rows)
print("A4 minimal nonsplittings, all single-copy hosts and all ideal contexts:",
      len(rows),"distinct (direction,monomial,center); counts",sorted(cnt.items()),
      "failures",len(fail),flush=True)
describe(T,B,ar,out)
for i,A in enumerate(U):
    js=sorted({T[j] for j,L,H in bad if H>>i&1})
    if js: print("outstanding",A,js)

# Repeating a whole realization k times keeps its two endpoint heights
# separated by 2k*v. Test the consecutive neighbors of the scaled midpoint,
# not the original endpoints of that wider interval.
for k in (2,3,4):
    scaled={(j,tuple(sorted(xs*k)),h*k)
            for j,z in enumerate(out) if z is not None
            for ratio,xs,h,tr in [z]}
    outk,cntk,failk=assess(T,B,V,ar,scaled)
    print("A4 scaled minimum realizations k =",k,flush=True)
    describe(T,B,ar,outk)

print("A6 branching orbit: triangle counts, nonorientable targets/systems, maximal system sizes",flush=True)
N=9
reps=sorted({canon(t,N) for t in tris(0,N-1) if geom(t)[1]})
for i,T in enumerate(reps):
    U,B,bra,P,S,systems=info(T)
    turns=[[(1<<a)|(1<<b) for a,b in combinations(F,2)] for F in bra]
    unorient=[h for h in systems if any(all(h>>m&1 for m in tr) for tr in turns)]
    distinct=set(unorient)
    maxima=[h for h in distinct if not any(h!=k and h&k==h for k in distinct)]
    print(i,len(bra),len(unorient),len(distinct),len(maxima),
          sorted(Counter(h.bit_count() for h in maxima).items()),flush=True)
```
