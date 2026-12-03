```python
from itertools import combinations
from fractions import Fraction as F
from math import lcm
import numpy as np
from scipy.optimize import linprog

# Seek one conditional sampling rule that works for EVERY exterior law.
# Lower bounds affine in the four mask bits have fixed expectation.
P = [(i,(i+1)%8) for i in range(8)] + [(0,4)]
ports = (1,3,5,7)
opts = []
for m in range(16):
    blocked = sum(1<<p for j,p in enumerate(ports) if m>>j&1)
    ss = [s for s in range(256) if not s&blocked and
          all(not (s>>i & s>>j & 1) for i,j in P)]
    opts.append([s for s in ss if not any(s!=t and s&t==s for t in ss)])
atoms = [(m,s) for m in range(16) for s in opts[m]]
N = len(atoms)
# Nonnegative a+,a- represent slopes. For every m and i require
# 8 P(i selected | m) >= 3 + sum_j a[i,j]*(8*m_j-3).
eq = np.zeros((16,N+64), dtype=int)
ub = np.zeros((128,N+64), dtype=int)
for k,(m,s) in enumerate(atoms):
    eq[m,k] = 1
    for i in range(8):
        ub[8*m+i,k] = -8*((s>>i)&1)
for m in range(16):
    for i in range(8):
        for j in range(4):
            t = 8*((m>>j)&1)-3
            ub[8*m+i,N+4*i+j] = t
            ub[8*m+i,N+32+4*i+j] = -t
r = linprog([0]*N+[1]*64,A_eq=eq,b_eq=[1]*16,
            A_ub=ub,b_ub=[-3]*128,method="highs")
if r.success:
    sol = [F(float(x)).limit_denominator(1000000) for x in r.x]
    D = lcm(*(x.denominator for x in sol))
    z = [int(x*D) for x in sol]
    assert min(z)>=0
    assert all(sum(int(t)*x for t,x in zip(row,z))==D for row in eq)
    assert all(sum(int(t)*x for t,x in zip(row,z))<=-3*D for row in ub)
    print("Exact universal affine rule, common denominator",D)
    print("Slopes times denominator:",[tuple(z[N+4*i+j]-z[N+32+4*i+j] for j in range(4)) for i in range(8)])
    for m in range(16):
        print(m,[(s,z[k]) for k,(b,s) in enumerate(atoms) if b==m and z[k]])
else:
    print("No affine certificate obtained:",r.message)

# Exact cross-check of all identifications/deletions via restriction to
# faces of the four-mask polytope. Unused slots duplicate the first
# real bit in the lift, or a fresh Bernoulli(3/8) if there is none.
from functools import cache
from collections import Counter
from math import gcd
cols = [tuple([1]+[(m>>j)&1 for j in range(4)]) for m in range(16)] + [(8,3,3,3,3)]
@cache
def det(ids):
    n=len(ids)
    if n==0: return 1
    return sum((-1)**(n-1+j)*cols[i][n-1]*det(ids[:j]+ids[j+1:])
               for j,i in enumerate(ids) if cols[i][n-1])
V=set()
for b in combinations(range(16),5):
    d=det(b)
    if not d: continue
    a=[det(b[:i]+(16,)+b[i+1:]) for i in range(5)]
    if not all(x*d>=0 for x in a): continue
    v=[0]*16
    for x,m in zip(a,b): v[m]=abs(x)
    g=gcd(*v,abs(d))
    V.add(tuple(x//g for x in v)+(abs(d)//g,))
assert len(V)==130
supports=[sum(1<<m for m,x in enumerate(v[:16]) if x) for v in V]

def markings(t=(),k=0):
    if len(t)==4:
        yield t,k
    else:
        yield from markings(t+(-1,),k)
        for j in range(k+1):
            if t.count(j)<3:
                yield from markings(t+(j,),max(k,j+1))

stats=Counter()
face_sizes=Counter()
for t,k in markings():
    pairs=list(combinations(range(k),2))
    for a in range(1<<len(pairs)):
        edges=[e for j,e in enumerate(pairs) if a>>j&1]
        if any(t.count(i)+sum(i in e for e in edges)>3 for i in range(k)): continue
        if any(all(e in edges for e in combinations(tr,2)) for tr in combinations(range(k),3)): continue
        # These are local signatures; planarity can only eliminate cases.
        # All ports are mutually nonadjacent, so matching exterior labels
        # on two ports creates no triangle in P.
        allowed=0
        for ext in range(1<<max(k,1)):
            if any(ext>>i & ext>>j & 1 for i,j in edges): continue
            m=sum(((ext>>max(j,0))&1)<<i for i,j in enumerate(t))
            allowed |= 1<<m
        nv=sum((s&~allowed)==0 for s in supports)
        assert nv>0
        stats[4-t.count(-1),k]+=1
        face_sizes[4-t.count(-1),k,nv]+=1
for key,n in sorted(stats.items()):
    print("cut edges, distinct attachments",key,"local signatures",n,
          "face vertex counts:frequencies",
          sorted((nv,c) for (a,k,nv),c in face_sizes.items() if (a,k)==key))
```
