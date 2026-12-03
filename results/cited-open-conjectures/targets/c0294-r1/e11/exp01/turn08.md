```python
from itertools import combinations, combinations_with_replacement
from collections import Counter
from fractions import Fraction
import numpy as np

# Independent Hall lower certificate. No orientation optimizer or SAT here:
# in every completion sum_{v in U} d+(v) >= e(U) + forced(U, outside U).
# Maximize this bound minus k|U| to certify each hinge sum (d+ - k)_+.
W = (0, 0, 120, 320, 520, 780, 1560)  # units of 1/39
g = [W[abs(i-6)] for i in range(13)]
delta = [g[k+1]-2*g[k]+g[k-1] for k in range(1,12)]
assert min(delta) >= 0
affine = 15*g[0] + 90*(g[1]-g[0])
U = np.arange(1<<15, dtype=np.int32)
inside = [((U>>i)&1).astype(np.int16) for i in range(15)]
size = sum(inside)
edges = [(i,j) for i,j in combinations(range(15),2) if i//3 != j//3]
internal = sum(inside[i]*inside[j] for i,j in edges)
cross = {(i,j):inside[i]*(1-inside[j]) for i,j in edges+[(v,u) for u,v in edges]}
sizes = np.arange(16)
mins = {}
bounds = []
for m in (1,2,3):
    d = m-1
    def rows(cap):
        return [(a,cap-a-e,e) for e in range(min(d,cap)+1) for a in range(cap-e+1)]
    for first in rows(3-m):
        for rest in combinations_with_replacement(rows(3),4):
            T = (first,)+rest
            na,nb,nd = map(sum,zip(*T))
            if na>nb or nd!=d: continue
            groups = sum(([0]*a+[1]*b+[3]*e+([2]*m if i==0 else [])
                          for i,(a,b,e) in enumerate(T)),[])
            f = internal.copy()
            for i,j in edges:
                if (groups[i],groups[j]) in ((1,0),(1,2),(2,0)):
                    f += cross[i,j]
                elif (groups[j],groups[i]) in ((1,0),(1,2),(2,0)):
                    f += cross[j,i]
            best = np.full(16,-1000,dtype=np.int16)
            np.maximum.at(best,size,f)
            h = tuple(int(max(best-k*sizes)) for k in range(1,12))
            bounds.append(h)
            cost = affine+sum(a*b for a,b in zip(delta,h))
            key = (m,na)
            if key not in mins: mins[key]=[0,cost]
            mins[key][0]+=1
            mins[key][1]=min(mins[key][1],cost)
print("Hall certificate (|I|,|A|): (#templates, lower bound in units 1/39)")
for m in (1,2,3):
    print(m, sorted((a,n,v) for (i,a),(n,v) in mins.items() if i==m))
assert sum(n for n,v in mins.values())==206 and min(v for n,v in mins.values())==1560

# A simpler end certificate: at most 2 backward edges for a two-cycle
# factor and at most 6 otherwise. No exceptional length-specific bounds.
def end(t,back):
    return t*(15-t)//2-min(t,15-t,5)-back
def eq(n,s):
    if not n: return 0 if not s else 10**9
    if abs(s)>6*n: return 10**9
    k,j=divmod(abs(s),n)
    return (n-j)*W[k]+(j*W[k+1] if j else 0)
tests=[]
for t in range(3,13):
    for u in range(3,16-t):
        n = 15-t-u
        if n in (1,2): continue
        back = 2 if not n else 6
        l,h=end(t,back),end(u,back)
        tests.append((t,u,l,h))
        if t>u: continue
        best=min((eq(t,a)+eq(u,b)+eq(n,a-b),a,b)
                 for a in range(l,6*t+1) for b in range(h,6*u+1))
        print("end lengths",t,u,"sum requirements",l,h,"cost >=",Fraction(best[0],39))
        assert best[0]>=1560

# Seed is not convex. Apply the individual hinge certificates to its signed
# profiles in BOTH orientations. The reverse orientations of the Hall
# templates cover the omitted |A|>|B| cases.
seed=(0,1,4,11,17,35,34)
def subs(j,slots,bud,bal,sc):
    if not j:
        if not bal:
            s=tuple(sorted(sc+(0,)*slots))
            if s>=tuple(-x for x in s[::-1]): yield s
        return
    for n in range(min(slots,bud//seed[j])+1):
        for p in range(n+1):
            b=bal+j*(2*p-n)
            if abs(b)<=(j-1)*(slots-n):
                yield from subs(j-1,slots-n,bud-n*seed[j],b,sc+(-j,)*(n-p)+(j,)*p)
H=np.asarray(bounds)
stats=Counter()
for s in subs(6,15,39,0,()):
    possible=False
    for sg in (-1,1):
        h=[sum(max(0,6+sg*x-k) for x in s) for k in range(1,12)]
        possible |= bool(np.any(np.all(H<=h,axis=1)))
    ends=any(-sum(s[:t])>=l and sum(s[-u:])>=h for t,u,l,h in tests)
    assert not possible and not ends,(s,possible,ends)
    old=sum((22 if abs(x)==4 else seed[abs(x)]) for x in s)
    stats['old' if old<40 else (sum(abs(x)==4 for x in s),
          sum(seed[abs(x)] for x in s if abs(x)!=4))]+=1
print("independently excluded seed profiles by type:",dict(stats))
```
