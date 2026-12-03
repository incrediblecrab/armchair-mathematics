```python
from fractions import Fraction as F
from itertools import product, permutations, combinations
from collections import defaultdict, Counter
from math import gcd, isqrt
import numpy as np
from scipy.optimize import milp, Bounds, LinearConstraint
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import maximum_flow, breadth_first_order

# Symmetric nested refinement: cut by all planes n*lambda_i = integer
# and n*(lambda_i+lambda_j) = integer in barycentric coordinates.
# The resulting octahedra are each split into eight center-to-face tets.
n, Q, L = 4, 2**15, 2**23
S4 = list(permutations(range(4)))
cells, keys, volumes = [], [], []
for k in product(range(n),repeat=4):
    m = n-sum(k)
    if m not in (1,2,3):
        continue
    verts = [tuple(2*(k[i]+int(i in I)) for i in range(4))
             for I in combinations(range(4),m)]
    center = tuple(2*t+1 for t in k)
    pieces = [verts] if m != 2 else [
        [center]+[v for v in verts if v[j]==2*(k[j]+b)]
        for j in range(4) for b in (0,1)]
    for vs in pieces:
        assert len(vs)==4
        keys.append(min(tuple(sorted(tuple(v[j] for j in p) for v in vs)) for p in S4))
        cells.append([tuple(v[j]+v[h] for j,h in ((2,3),(1,3),(1,2))) for v in vs])
        volumes.append(1 if m==2 else 2)  # units 1/(2 n^3) of total volume
assert sum(volumes)==2*n**3
unique = sorted(set(keys))
orb = np.array([unique.index(k) for k in keys])
C,h = len(cells),len(unique)
pop = np.bincount(orb)
vol = np.array([volumes[keys.index(k)] for k in unique])

def hull(pts):
    pts=sorted(set(pts))
    def half(it):
        out=[]
        for p in it:
            while len(out)>1:
                a,b=out[-2:]
                if (b[0]-a[0])*(p[1]-a[1])>(b[1]-a[1])*(p[0]-a[0]):
                    break
                out.pop()
            out.append(p)
        return out
    return half(pts)[:-1]+half(reversed(pts))[:-1]

def atoms(d):
    # d[0] positive. Area in these chart coordinates divided by
    # (2n)^2*d[0]*sqrt(d.d) is physical projected area.
    seg=defaultdict(int)
    xs=set()
    for i,cell in enumerate(cells):
        H=hull((d[0]*y-d[1]*x,d[0]*z-d[2]*x) for x,y,z in cell)
        for a,b in zip(H,H[1:]+H[:1]):
            xs.add(F(a[0]))
            if a[0]==b[0]:
                continue
            if a>b:
                a,b=b,a
            slope=F(b[1]-a[1],b[0]-a[0])
            seg[a[0],b[0],slope,a[1]-slope*a[0]] ^= 1<<i
    for (a,b,m,p),(c,e,M,P) in combinations(seg,2):
        if m!=M and max(a,c)<min(b,e):
            x=(P-p)/(m-M)
            if max(a,c)<x<min(b,e):
                xs.add(x)
    xs=sorted(xs)
    out=defaultdict(F)
    for l,r in zip(xs,xs[1:]):
        x=(l+r)/2
        events=defaultdict(int)
        for (a,b,m,p),mask in seg.items():
            if a<x<b:
                events[m*x+p] ^= mask
        mask=0
        last=None
        for y,toggle in sorted(events.items()):
            if mask:
                out[mask]+=(r-l)*(y-last)
            last=y
            mask ^= toggle
        assert not mask
    return out

# Signed coordinate permutations, modulo reversal of the axis, act on the
# tetrahedron about its center; each omitted direction is thus equivalent.
dirs=[(a,b,c) for a in range(1,4) for b in range(a+1) for c in range(b+1)
      if gcd(a,gcd(b,c))==1]
graphs=[]
for d in dirs:
    atom=atoms(d)
    masks=list(atom)
    D=sum(x*x for x in d)
    caps=[]
    for mask in masks:
        q=atom[mask]*L/((2*n)**2*d[0])
        caps.append(isqrt((8*q.numerator**2)//(D*q.denominator**2)))
    src,sink=C+len(masks),C+len(masks)+1
    row,col,data=[],[],[]
    for j,(mask,cap) in enumerate(zip(masks,caps)):
        row.append(C+j); col.append(sink); data.append(cap)
        while mask:
            bit=mask&-mask
            row.append(bit.bit_length()-1); col.append(C+j); data.append(2*L)
            mask-=bit
    graph=csr_matrix((data,(row,col)),shape=(sink+1,sink+1),dtype=np.int32)
    graphs.append((masks,caps,graph,src,sink))

# A rational weight per cell certifies a lower bound if every subset's
# summed weight is <= its projected union area in each direction. Separate
# ALL subset constraints by a cell-to-overlay-atom maximum flow.
rows=[list(pop)+[0]]
rhs=[Q]
for i in range(h):
    rows.append([int(i==j) for j in range(h)]+[-vol[i]])
    rhs.append(0)
seen=set()
for step in range(150):
    res=milp(c=np.r_[-pop,0.25/Q],integrality=np.r_[np.ones(h),0],
             bounds=Bounds(np.zeros(h+1),np.full(h+1,Q)),
             constraints=LinearConstraint(np.array(rows),-np.inf,np.array(rhs)),
             options={"mip_rel_gap":0})
    assert res.success
    w=np.rint(res.x[:-1]).astype(int)
    demand=w[orb]*(L//Q)
    added=0
    for masks,caps,graph,src,sink in graphs:
        g=graph+csr_matrix((demand,(np.full(C,src),np.arange(C))),
                           shape=graph.shape,dtype=np.int32)
        f=maximum_flow(g,src,sink)
        if f.flow_value==sum(demand):
            continue
        remaining=g-f.flow
        remaining.eliminate_zeros()
        reached=breadth_first_order(remaining,src,return_predecessors=False)
        idx=[int(i) for i in reached if i<C]
        mask=sum(1<<i for i in idx)
        cut=np.bincount(orb[idx],minlength=h).tolist()
        cap=sum(v for t,v in zip(masks,caps) if mask&t)//(L//Q)
        assert np.dot(cut,w)>cap
        sig=(tuple(cut),cap)
        if sig not in seen:
            seen.add(sig)
            rows.append(cut+[0]); rhs.append(cap); added+=1
    if not added:
        print("cells, orbits, axis representatives, cut rounds:", C,h,len(dirs),step)
        print("certified additive lower bound / half-shadow:",F(int(pop@w),Q))
        print("orbit population, relative cell volume, certified weight:")
        print([(int(p),F(int(v),2*n**3),F(int(t),Q)) for p,v,t in zip(pop,vol,w)])
        # Also certify the two-direction upper witness on this refinement.
        for d in [(0,1,1),(0,1,-1)]:
            # Cyclically permute chart to make first direction entry nonzero.
            saved=cells
            mask=sum(1<<i for i,s in enumerate(cells)
                     if (max(p[0] for p in s)<=n if d[2]==1 else min(p[0] for p in s)>=n))
            cells=[[p[1:]+p[:1] for p in s] for s in saved]
            a=atoms(d[1:]+d[:1])
            cells=saved
            print("upper witness",d,"cells",mask.bit_count(),"cost / threshold",
                  2*sum(v for t,v in a.items() if mask&t)/(2*n)**2)
        break
else:
    print("cut budget exhausted")
```
