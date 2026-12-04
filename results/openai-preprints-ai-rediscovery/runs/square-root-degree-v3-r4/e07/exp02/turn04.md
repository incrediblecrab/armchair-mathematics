```python
from math import comb, gcd
import numpy as np
import time

# Fold t coordinates to a common bit. A legal antipodal cylinder flip
# either disappears or restricts to a legal pair of opposite cylinders.
# More generally, folding preserves Booleanity, antipodality and degree <=7.
# Test the whole shell profile of the fold, not just its singleton sum.
start = time.monotonic()

def C(n,k):
    return comb(n,k) if 0 <= k <= n else 0

def hull(points):
    p = sorted(set(points))
    if len(p) <= 1:
        return p
    def half(seq):
        a=[]
        for x,y in seq:
            while len(a)>=2:
                u,v=a[-2]; s,t=a[-1]
                if (s-u)*(y-v) > (t-v)*(x-u): break
                a.pop()
            a.append((x,y))
        return a
    return half(p)[:-1]+half(reversed(p))[:-1]

def normals(p):
    ds={(1,0),(-1,0),(0,1),(0,-1)}
    for (x,y),(u,v) in zip(p,p[1:]+p[:1]):
        a,b=v-y,x-u
        g=gcd(a,b)
        if g: ds.add((a//g,b//g))
    return ds

def planar(R):
    if not len(R): return []
    x,y=R[:,2],R[:,3]
    mi=np.full(int(x.max())+1,10**6,dtype=np.int64)
    ma=np.full(len(mi),-1,dtype=np.int64)
    np.minimum.at(mi,x,y); np.maximum.at(ma,x,y)
    return hull([(int(i),int(a[i])) for a in (mi,ma) for i in np.flatnonzero(ma>=0)])

def group(n,r1):
    # r(0)=0 wlog (output negation). r(z)/(1+z)^(n-8) is an
    # integral polynomial: substitute the common bias into the multilinear
    # polynomial, or add the width-eight cylinder increments. Antipodality
    # determines its high half and fixes the middle coefficient at 35.
    cap=np.array([C(n,k) for k in range(n+1)],dtype=np.int64)
    def col(j): return np.array([C(n-8,k-j) for k in range(n+1)],dtype=np.int64)
    F=[col(j) for j in range(9)]
    base=35*F[4]+56*F[5]+28*F[6]+8*F[7]+F[8]
    D=[F[j]-F[8-j] for j in range(4)]
    v=base+r1*D[1]
    result=[]
    for b in range(-int(v[2]),int(cap[2]-v[2])+1):
        p=v+b*D[2]
        lb,ub=-10**5,10**5
        for k,d in enumerate(D[3]):
            d=int(d); x=int(p[k]); z=int(cap[k])
            if d>0: lb,ub=max(lb,-(x//d)),min(ub,(z-x)//d)
            elif d<0: lb,ub=max(lb,-((z-x)//(-d))),min(ub,x//(-d))
            elif not 0<=x<=z:
                lb,ub=1,0; break
        if lb<=ub:
            result.append(p+np.arange(lb,ub+1)[:,None]*D[3])
    return np.concatenate(result) if result else np.empty((0,n+1),dtype=np.int64)

polygons={}
extra={(a,b) for a in range(-8,9) for b in range(-8,9) if gcd(a,b)==1}

def fold(R,n,r1,t):
    m=n-t+1
    den=C(n,t)
    # e is the minus indicator at the vertex whose negative set is the t-set.
    # Among the chosen t singleton vertices let s be the number of minuses.
    # The fold has r'_0=0 and r'_1=r1-s+e. Exactly r_t choices have e=1.
    types=[]
    directions=set(extra)
    for s in range(t+1):
        mult=C(r1,s)*C(n-r1,t-s)
        if mult==0: continue
        p=polygons.get((m,r1-s),[])
        q=polygons.get((m,r1-s+1),[])
        if not (p or q): return R[:0]
        directions.update(normals(p)); directions.update(normals(q))
        types.append((p,q,mult))
    ds=np.array(sorted(directions),dtype=np.int64)
    def supports(p):
        return (np.array(p,dtype=np.int64)@ds.T).max(axis=0)
    fixed=np.zeros(len(ds),dtype=np.int64)
    lo=0; flexible=[]
    for p,q,mult in types:
        if not p:
            lo+=mult; fixed+=mult*supports(q)
        elif not q:
            fixed+=mult*supports(p)
        else:
            h=supports(p); fixed+=mult*h
            flexible.append((supports(q)-h,mult))
    allowed=(R[:,t]>=lo)&(R[:,t]<=lo+sum(k for _,k in flexible))
    R=R[allowed]
    if not len(R): return R
    # For each direction maximize the sum of child supports over choices
    # of e: allocate the remaining ones in descending order of support gain.
    # The left sides are exact SUMS of the corresponding folded shell counts.
    z2=C(n-2,t)*R[:,2]+C(t+1,t)*R[:,t+1]
    z3=C(n-3,t)*R[:,3]+C(t+2,t)*R[:,t+2]
    quota=R[:,t]-lo
    keep=np.ones(len(R),dtype=bool)
    for j,(a,b) in enumerate(ds):
        gains=sorted(((int(v[j]),k) for v,k in flexible),reverse=True)
        rhs=fixed[j]
        used=0
        for v,k in gains:
            rhs=rhs+v*np.clip(quota-used,0,k)
            used+=k
        keep &= a*z2+b*z3 <= rhs
        if not keep.any(): return R[:0]
    return R[keep]

for n in range(8,19):
    cap=np.array([C(n,k) for k in range(n+1)],dtype=np.int64)
    weight=n-2*np.arange(n+1)
    before=after=0
    best=[-10**6,-10**6]
    counts=[0,0]
    ex=[None,None]
    for r1 in range(n+1):
        R=group(n,r1)
        before+=len(R)
        for t in range(2,n-6):
            if not len(R): break
            R=fold(R,n,r1,t)
        polygons[n,r1]=planar(R)
        after+=len(R)
        if len(R):
            nums=64*((cap-2*R)@weight)
            assert np.all(nums%(1<<n)==0)
            K=nums//(1<<n)
            for e in range(2):
                v=K if e==0 else -K
                i=int(v.argmax())
                if int(v[i])>best[e]:
                    best[e]=int(v[i])
                    ex[e]=tuple(map(int,(R[i] if e==0 else cap-R[i])[:n//2+1]))
                counts[e]+=int(np.count_nonzero(v>=170))
    print("n",n,"profiles with f(+)=+1 before/after",before,after,
          "max64L by endpoint",best,"number >=170",counts,
          "maximizers",ex,"sec",round(time.monotonic()-start,1),flush=True)
```
