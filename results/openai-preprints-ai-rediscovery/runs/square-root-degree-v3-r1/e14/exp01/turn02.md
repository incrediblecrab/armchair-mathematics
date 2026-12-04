```python
import itertools as I
from math import comb
from fractions import Fraction as F
import numpy as np
from scipy.optimize import linprog

# Full five-point separation: fix the first three positive vertices up to
# coordinate permutations, then minimize over both remaining vertices jointly.
# Row permutations, global bit complement, and global weight negation preserve
# validity. Repeated vertices are allowed, hence non-unit merged weights too.
def experiment(n,d):
    N=1<<n
    U=np.arange(N)
    wt=np.array([i.bit_count() for i in U])
    key=lambda x,y:(min(wt[x],wt[y]),max(wt[x],wt[y]),wt[x&y])
    keys=sorted({key(x,y) for x in U for y in U})
    idx={k:i for i,k in enumerate(keys)}
    ix=np.array([[idx[key(x,y)] for y in U] for x in U])
    cols=[k for k in keys if k[1]<=d and (k[0]+k[1])%2==0]
    W=1-2*(wt[U[:,None]&U]%2)
    reps=[((1<<a)-1,((1<<h)-1)|(((1<<(b-h))-1)<<a)) for a,b,h in keys]
    A=[]
    for a,b,h in cols:
        s,t=np.where(ix==idx[a,b,h])
        A.append([np.mean(W[x,s]*W[y,t]) for x,y in reps])
    A=np.array(A).T
    obj=np.array([float(a==b==1) for a,b,h in cols])
    diag=A[[idx[i,i,i] for i in range(n+1)]]
    # Build triples from the histogram of 8 possible columns, deduplicating
    # their full histogram orbits (pair overlaps alone do not classify triples).
    perms=[np.array([sum(((j>>p[i])&1)<<i for i in range(3))^neg
                     for j in range(8)]) for p in I.permutations(range(3))
                     for neg in [0,7]]
    triples=[]
    for hist0 in I.combinations_with_replacement(range(8),n):
        hist=np.bincount(hist0,minlength=8)
        if any(tuple(hist[p])<tuple(hist) for p in perms): continue
        triples.append(tuple(sum(((v>>i)&1)<<k for k,v in enumerate(hist0))
                             for i in range(3)))
    rows=[*A,*-A]; rhs=[1.]*(2*len(A)); seen=set()
    def solve():
        r=linprog(-obj,A_ub=rows,b_ub=rhs,A_eq=diag,b_eq=np.ones(n+1),
                  bounds=(None,None),method='highs')
        assert r.success,r.message
        return r
    def add(pts,weights):
        key0=tuple(sorted((int(ix[x,y]),u*v) for i,(x,u) in enumerate(zip(pts,weights))
                          for y,v in zip(pts[i+1:],weights[i+1:])))
        if key0 in seen:return
        seen.add(key0)
        rows.append(-sum(v*A[i] for i,v in key0));rhs.append((len(pts)-1)/2)
    def val(r):return str(F(-r.fun).limit_denominator(10**7))
    print("n,d",n,d,"pair only",val(solve()),flush=True)
    for tri in triples:
        for w in [(1,s,t) for s,t in I.product([1,-1],repeat=2)]:
            add(tri,w)
    r=solve()
    print("all signed triangles",val(r),"triple orbits",len(triples),flush=True)
    for step in range(80):
        K=(A@r.x)[ix]; new=[]
        for x,y,z in triples:
            base=K[x,y]+K[y,z]+K[x,z]
            v=K[x]+K[y]+K[z]
            for a,b in [(1,1),(1,-1),(-1,-1)]:
                # The actual inequality is base + a*v[i]+b*v[j]+a*b*K[i,j] >= -2.
                scores=(a*v[:,None]+b*v[None,:])+(a*b)*K
                i,j=np.unravel_index(scores.argmin(),scores.shape)
                excess=base+scores[i,j]+2
                if excess < -1e-7:
                    new.append((excess,(x,y,z,int(i),int(j)),(1,1,1,a,b)))
        if not new:break
        for _,pts,weights in sorted(new)[:160]:add(pts,weights)
        r=solve()
    print("five",val(r),"iterations",step,"complete separation",not new,
          "min Gram eigenvalue",round(np.linalg.eigvalsh((A@r.x)[ix])[0],7),
          flush=True)
    if n==7:
        print("orbit primal",[(c,str(F(v).limit_denominator(10**6)))
              for c,v in zip(cols,r.x) if abs(v)>1e-8],flush=True)

for n,d in [(7,3),(8,3),(7,4)]:
    experiment(n,d)
```
