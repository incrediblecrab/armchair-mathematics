```python
from itertools import product, permutations, combinations
from collections import defaultdict, Counter
from fractions import Fraction as F
from math import gcd, lcm, isqrt
from time import monotonic
import numpy as np
from scipy.optimize import linprog, milp, Bounds, LinearConstraint
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import maximum_flow, breadth_first_order

# Refine the second experiment dyadically. Use an integer vertical-slab
# sweep: only segment pairs whose vertical order actually reverses inside
# a slab create an internal breakpoint.
n, L, Q = 8, 2**27, 2**21
start = monotonic()
cells, orb, size, labels = [], [], [], {}
for k in product(range(n),repeat=4):
    m = n-sum(k)
    if m not in (1,2,3): continue
    vs = [tuple(2*(k[i]+(i in I)) for i in range(4)) for I in combinations(range(4),m)]
    for j,b in (product(range(4),range(2)) if m==2 else [(0,0)]):
        p = ([tuple(2*x+1 for x in k)]+[v for v in vs if v[j]==2*(k[j]+b)]
             if m==2 else vs)
        key = (tuple(sorted(k)),m,k[j],b) if m==2 else (tuple(sorted(k)),m)
        if key not in labels:
            labels[key] = len(labels)
            size.append(1 if m==2 else 2)
        orb.append(labels[key])
        cells.append(tuple((v[2]+v[3],v[1]+v[3],v[1]+v[2]) for v in p))
orb=np.array(orb)
pop=np.bincount(orb)
C,h=len(cells),len(labels)
assert pop@size==2*n**3

def hull(pts):
    pts=sorted(set(pts))
    def half(it):
        out=[]
        for p in it:
            while len(out)>1:
                a,b=out[-2:]
                if (b[0]-a[0])*(p[1]-a[1])>(b[1]-a[1])*(p[0]-a[0]): break
                out.pop()
            out.append(p)
        return out
    return half(pts)[:-1]+half(reversed(pts))[:-1]

def overlay(d):
    a,b,c=d
    seg=defaultdict(int)
    for i,cell in enumerate(cells):
        poly=hull((a*y-b*x,a*z-c*x) for x,y,z in cell)
        for p,q in zip(poly,poly[1:]+poly[:1]):
            if p[0]==q[0]: continue
            if p>q: p,q=q,p
            seg[p,q]^=1<<i
    H=lcm(*(q[0]-p[0] for p,q in seg))
    slabs=defaultdict(lambda:defaultdict(int))
    for (p,q),mask in seg.items():
        slope=H*(q[1]-p[1])//(q[0]-p[0])
        for x in range(p[0],q[0]):
            slabs[x][H*p[1]+(x-p[0])*slope,slope]^=mask
    blocks=defaultdict(lambda:defaultdict(int))
    for slab in slabs.values():
        lines=sorted((y,m,mask) for (y,m),mask in slab.items() if mask)
        M=min(m for _,m,_ in lines)
        cuts={F(0),F(1)}
        for i,(y,m,_) in enumerate(lines):
            j=i+1
            while j<len(lines):
                Y,B,_=lines[j]
                if Y-y>=m-M: break
                if Y>y and Y+B<y+m: cuts.add(F(Y-y,m-B))
                j+=1
        cuts=sorted(cuts)
        for left,right in zip(cuts,cuts[1:]):
            mid=(left+right)/2
            s,t=mid.numerator,mid.denominator
            weights=blocks[(right-left)/(H*t)]
            active=last=0
            for y,mask in sorted((t*y+s*m,mask) for y,m,mask in lines):
                if active: weights[active]+=y-last
                active^=mask
                last=y
            assert not active
    atom=defaultdict(F)
    for coef,weights in blocks.items():
        for mask,v in weights.items(): atom[mask]+=coef*v
    return atom

def makegraph(d):
    atom=overlay(d)
    masks=list(atom)
    D=sum(x*x for x in d)
    caps=[]
    for mask in masks:
        q=atom[mask]*L/((2*n)**2*d[0])
        caps.append(isqrt((8*q.numerator**2)//(D*q.denominator**2)))
    src=C+len(masks)
    sink=src+1
    row=list(range(C,src))
    col=[sink]*len(masks)
    val=caps[:]
    for j,mask in enumerate(masks,C):
        while mask:
            bit=mask&-mask
            row.append(bit.bit_length()-1)
            col.append(j)
            val.append(L+1)
            mask-=bit
    graph=csr_matrix((val,(row,col)),shape=(sink+1,sink+1),dtype=np.int32)
    return masks,caps,graph,src,sink

dirs=sorted(((a,b,c) for a in range(1,5) for b in range(a+1) for c in range(b+1)
             if gcd(a,gcd(b,c))==1),key=lambda d:(d!=(1,1,0),d))
graphs=[makegraph(d) for d in dirs]
print("cells, orbits, direction classes, total atoms, preparation seconds:",
      C,h,len(dirs),sum(len(g[0]) for g in graphs),round(monotonic()-start,1),flush=True)

# Feasibility cutting planes. Every new row comes from an integer min-cut;
# use the LP only to propose the next weights. End with a simultaneous
# integer-flow check at full target mass; no reliance on LP tolerances.
rows,rhs=[],[]
for i in range(h):
    rows.append([int(j==i) for j in range(h)]+[-size[i]])
    rhs.append(0)
seen=set()
eq=np.r_[pop,0]
deadline=start+274
for step in range(180):
    if monotonic()>deadline:
        print("time budget at separation round",step); break
    r=linprog(np.r_[np.zeros(h),1.],A_ub=np.array(rows),b_ub=rhs,
              A_eq=eq[None,:],b_eq=[Q],bounds=(0,None),method="highs")
    if not r.success:
        print("rounded-capacity feasibility LP:",r.message); break
    w=np.floor(np.maximum(r.x[:-1],0)+1e-7).astype(int)
    rem=int(Q-pop@w)
    js=[j for j in range(h) if rem%pop[j]==0 and w[j]+rem//pop[j]>=0]
    assert js
    j=max(js,key=lambda j:(r.x[j]-w[j],pop[j]))
    w[j]+=rem//pop[j]
    def separate(w):
        demand=w[orb]*(L//Q)
        assert sum(demand)==L and min(demand)>=0
        violations=[]
        for d,(masks,caps,g,src,sink) in zip(dirs,graphs):
            G=g+csr_matrix((demand,(np.full(C,src),np.arange(C))),shape=g.shape,dtype=np.int32)
            f=maximum_flow(G,src,sink)
            if f.flow_value==L: continue
            R=G-f.flow
            R.eliminate_zeros()
            reach=breadth_first_order(R,src,return_predecessors=False)
            idx=[int(i) for i in reach if i<C]
            S=sum(1<<i for i in idx)
            cut=tuple(map(int,np.bincount(orb[idx],minlength=h)))
            cap=sum(v for t,v in zip(masks,caps) if S&t)//(L//Q)
            assert np.dot(cut,w)>cap
            violations.append((cut,cap))
        return violations
    violations=separate(w)
    if violations and all(pair in seen for pair in violations):
        mat=np.array(rows+[eq.tolist()])
        limit=np.r_[rhs,Q]
        r=milp(np.r_[np.zeros(h),1.],integrality=np.r_[np.ones(h),0],
               bounds=Bounds(np.zeros(h+1),np.full(h+1,Q)),
               constraints=LinearConstraint(mat,np.r_[np.full(len(rhs),-np.inf),Q],limit),
               options={"time_limit":8.0})
        if r.x is None:
            print("integer rounding stalled at round",step); break
        w=np.rint(r.x[:-1]).astype(int)
        violations=separate(w)
    if not violations:
        print("exact lower bound / half-shadow:",F(int(pop@w),Q),
              "cut rounds:",step,"elapsed:",round(monotonic()-start,1))
        print("cell orbit weights (mesh generation order), denominator",Q,":",list(map(int,w)))
        break
    for cut,cap in violations:
        if (cut,cap) not in seen:
            seen.add((cut,cap)); rows.append(list(cut)+[0]); rhs.append(cap)
else:
    print("separation budget exhausted")
```
