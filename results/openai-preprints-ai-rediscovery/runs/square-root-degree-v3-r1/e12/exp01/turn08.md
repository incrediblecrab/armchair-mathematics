```python
from collections import Counter
from itertools import combinations
from math import isqrt
import random
import numpy as np

# Compose disjoint packings with a separate continuation on each branch.
# A prefix row with width w and imbalance h contributes V(k-w,s+h)
# to the integer numerator V(k,s) at denominator 2^k. Rows too wide
# are discarded, not treated as leaves. V(k,s) maximizes the packed
# expectation of (s+total imbalance), before balancing the Boolean gate.

D=121
profiles={}
def add(name,rows):
    key=tuple(sorted((w,h,m) for (w,h),m in rows.items() if m and w>0))
    if key and key not in profiles: profiles[key]=name

# Every nonempty induced subtournament has a unique sink strongly
# connected component. For each strongly connected set B fix B minus,
# and all out-neighbors of B outside B plus. These cylinders and the
# all-plus point partition the cube, with potentially very different widths.
def components(name,out):
    n=len(out); full=(1<<n)-1
    inc=[sum(1<<j for j in range(n) if out[j]>>i&1) for i in range(n)]
    def reaches(b,arcs):
        seen=front=b & -b
        while front and seen!=b:
            x=front & -front
            nxt=arcs[x.bit_length()-1] & b & ~seen
            front=(front^x)|nxt
            seen |= nxt
        return seen==b
    union=[0]*(1<<n)
    rows=Counter({(n,n):1})
    for b in range(1,1<<n):
        x=b&-b
        union[b]=union[b^x]|out[x.bit_length()-1]
        if reaches(b,out) and reaches(b,inc):
            p=(union[b]&~b).bit_count()
            r=b.bit_count()
            rows[p+r,p-r]+=1
    assert sum(m*(1<<(n-w)) for (w,h),m in rows.items())==1<<n
    add(name,rows)
    add(name+" reversed signs",Counter({(w,-h):m for (w,h),m in rows.items()}))

rng=random.Random(437922)
for n in [3,4,5,6,7,8,9,10,11,12,13,15]:
    for t in range(14 if n<=11 else 7):
        out=[0]*n
        for i,j in combinations(range(n),2):
            cyclic=(j-i)*2<=n
            direct=cyclic if t==0 else (i%3==(j%3+1)%3 if i%3!=j%3 else cyclic) if t==1 else rng.randrange(2)
            a,b=(i,j) if direct else (j,i)
            out[a]|=1<<b
            if t>=5 and rng.randrange(8)<(t%4):
                out[b]|=1<<a
        components(f"SCC({n},{t})",out)

# All singleton sink rows of a regular tournament, including at arities
# too large for full SCC enumeration. Add the disjoint empty-minus point.
for w in range(2,D+1):
    for sign in (-1,1):
        m=2*w-1
        add(f"tournament({m},{sign})",
            Counter({(w,sign*(w-2)):m,(m,sign*m):1}))

# Known explicitly witnessed cyclic packings from preceding turns.
for w,n,groups in [(5,9,[(0,1,9)]),(5,10,[(0,2,20)]),
                     (7,11,[(0,1,11),(0,2,33),(0,3,11)]),
                     (7,15,[(0,2,45)]),(7,18,[(0,2,36)])]:
    for sign in (-1,1):
        add(f"cyclic({w},{n},{sign})",Counter({(w,sign*(w-2*r)):m for _,r,m in groups}))

# Fill a triangular table; the s range at width k is ±(D+1-k).
# Try both signs of every SCC family. Integer comparisons only.
items=list(profiles.items())
V=[]; picks=[]
for k in range(D+1):
    R=D+1-k
    best=np.array([max(0,s)*(1<<k) for s in range(-R,R+1)],dtype=object)
    winner=np.full(len(best),-1,dtype=int)
    if k:
        v=V[k-1][:-2]+V[k-1][2:]
        ok=v>best
        best[ok]=v[ok]; winner[ok]=-2
    for j,(key,name) in enumerate(items):
        v=None
        for w,h,m in key:
            if w>k: break
            a=V[k-w][w+h:w+h+len(best)]*m
            if v is None: v=a
            else: v+=a
        if v is None: continue
        ok=v>best
        best[ok]=v[ok]; winner[ok]=j
    V.append(best); picks.append(winner)

print("distinct prefix profiles",len(items))
top=[]
for k in range(1,D+1,2):
    for s in (-1,1):
        R=D+1-k
        num=2*V[k][R+s]-s*(1<<k)
        top.append((num*num/(k*4**k),k,s,num))
        assert num>=0
        if num*num>k*4**k:
            print("STRICT HIT",k,s,num,1<<k,flush=True)
for ratio2,k,s,num in sorted((t for t in top if t[1]>1),reverse=True)[:12]:
    i=picks[k][D+1-k+s]
    print("best",k,s,num,"/",1<<k,"gain^2/d",ratio2,
          "prefix",items[i][1] if i>=0 else ("binary" if i==-2 else "constant"))
for k in (7,15,31,61,121):
    print("width",k,"gain numerators at denominator",1<<k,
          [2*V[k][D+1-k+s]-s*(1<<k) for s in (-1,1)])
```
