```python
from itertools import product, combinations
from functools import lru_cache
from collections import Counter
from math import gcd, isqrt
import random
import time
from pysat.solvers import Solver

# Eliminate orientations by necessary conditions on their signs. A SAT
# assignment is only an unresolved case. All geometric tests use integers.
F = 8192
L = tuple(m for m in product(range(-1, 2), repeat=3) if m > (0, 0, 0))
N = len(L)
assert N == 13
def dot(x,y): return sum(a*b for a,b in zip(x,y))
def cross(x,y): return tuple(x[(i+1)%3]*y[(i+2)%3]-x[(i+2)%3]*y[(i+1)%3] for i in range(3))
def det(a,b,c): return dot(a,cross(b,c))
def neg(x): return tuple(-v for v in x)
def sub(x,y): return tuple(a-b for a,b in zip(x,y))
def up(x): return -(-x)
def sqrtup(x):
    y=isqrt(x)
    return y+(y*y!=x)
def ceildiv(x,y): return -((-x)//y)
def scale(k,x): return (min(k*x[0],k*x[1]),max(k*x[0],k*x[1]))
def add(x,y): return (x[0]+y[0],x[1]+y[1])
def mul(x,y):
    t=(x[0]*y[0],x[0]*y[1],x[1]*y[0],x[1]*y[1])
    return (min(t)//F,ceildiv(max(t),F))
def div(x,y):
    return (F*x[0]//y[x[1]<0 if False else int(x[0]>=0)],
            ceildiv(F*x[1],y[int(x[1]<0)]))
def mag(x): return max(-x[0],x[1])
def idot(x,y):
    lo=hi=0
    for (a,b),(c,d) in zip(x,y):
        t=(a*c,a*d,b*c,b*d)
        lo+=min(t); hi+=max(t)
    return lo,hi

pairs=list(combinations(range(2*N),2))
def bit(i,k): return 1+3*i+k
base=[]
D={}
nextid=1+6*N
for i,j in pairs:
    zz=range(nextid,nextid+3)
    nextid+=3
    for k,z in enumerate(zz):
        a,b=bit(i,k),bit(j,k)
        base.extend(([a,b,-z],[-a,-b,-z],[-a,b,z],[a,-b,z]))
    for h in range(4):
        D[i,j,h]=nextid
        nextid+=1
    for bits in product((0,1),repeat=3):
        base.append([(-z if t else z) for z,t in zip(zz,bits)]+[D[i,j,sum(bits)]])
for k in range(3):
    base.append([-bit(0,k)])
base.extend(([-bit(1,0),bit(1,1)],[-bit(1,1),bit(1,2)]))

# On each side each coordinate is one real linear form on the labels.
# Strict feasibility is open in orientation, so no tested coordinate
# need vanish. Rule out both forbidden sign patterns of each circuit.
for size in (3,4):
    for ids in combinations(range(N),size):
        v=[L[i] for i in ids]
        if size==4:
            coeff=[(-1)**i*det(*(v[:i]+v[i+1:])) for i in range(4)]
        else:
            if det(*v): continue
            coeff=next((x for x in (cross(a,b) for a,b in combinations(zip(*v),2))
                        if any(x)),(0,0,0))
        if not all(coeff): continue
        for side in (0,N):
            for k in range(3):
                clause=[bit(side+i,k)*(1 if c>0 else -1) for i,c in zip(ids,coeff)]
                base.extend((clause,[-x for x in clause]))

def incident(m,n):
    t=dot(m,n)
    return m if t==1 else neg(m) if t==-1 else None
idx={m:(i,1) for i,m in enumerate(L)}
idx.update({neg(m):(i,-1) for i,m in enumerate(L)})
def sameorth(side,m,n):
    i,a=idx[m]; j,b=idx[n]
    return D[side*N+min(i,j),side*N+max(i,j),0 if a==b else 3]

# Each template, when its Gram tests hold, gives a clause that forbids
# simultaneous common orthants by the parallel convex-witness argument.
templates=[]
for side in (0,1):
    for n in L:
        ms=[v for m in L if (v:=incident(m,n)) is not None]
        for a,b,c in combinations(ms,3):
            d=det(a,b,c)
            if not d: continue
            rows=(cross(b,c),cross(c,a),cross(a,b))
            tests=tuple((1-side,r if d>0 else neg(r),n) for r in rows)
            templates.append((tests,[-sameorth(side,a,b),-sameorth(side,a,c)]))
for a,b0 in combinations(L,2):
    for b in (b0,neg(b0)):
        ns=[v for n in L if (v:=incident(n,a)) is not None and dot(v,b)==1]
        for c,d in combinations(ns,2):
            tests=((0,a,sub(a,b)),(0,b,sub(b,a)),(1,c,sub(c,d)),(1,d,sub(d,c)))
            templates.append((tests,[-sameorth(0,a,b),-sameorth(1,c,d)]))

def analyze(cell,widths,parts):
    a,b,c,r,s=box=tuple((x,x+w) for x,w in zip(cell,widths))
    if r[1]**2+a[1]**2<F**2 or s[1]**2*F**2<r[0]**2*(F**2-c[1]**2):
        return "KZ",0
    @lru_cache(None)
    def vec(side,m):
        i,j,k=m
        u,t,z=(F*i,)*2,(F*j,)*2,(F*k,)*2
        if side==0:
            return add(u,add(scale(j,a),scale(k,b))),mul(r,add(t,scale(k,c))),scale(k,s)
        g=add(t,scale(-i,a))
        return u,div(g,r),div(add(z,add(scale(-1,mul(c,g)),scale(-i,b))),s)
    @lru_cache(None)
    def gram(side,m,n):
        return idot(vec(side,m),vec(side,n))
    v=[vec(j,m) for j in (0,1) for m in L]
    U=[sum(mag(t)**2 for t in x) for x in v]
    if min(U[:N])<F**2: return "KZ",0
    cuts=[]
    data=[]
    for i,j in pairs:
        mixed=(i<N<=j)
        if mixed:
            k=dot(L[i],L[j-N])*F**2
            kl=kh=k
        else:
            kl,kh=idot(v[i],v[j])
        minabs=max(0,kl,-kh)
        area=U[i]*U[j]-minabs**2
        assert area>=0
        err=sqrtup(8*area)
        # Upper bound on d*(v.w)+sqrt((9-d^2)*||v cross w||^2),
        # d=3-2h is the scalar product of the two cube-sign vectors.
        K=(3*kh, kh+err, -kl+err, -3*kl)
        banned=[]
        for h in range(4):
            impossible=(h==0 and kh<=0) or (h==3 and kl>=0)
            if mixed and 3*sqrtup(U[i]*U[j])+K[h]<=6*F**2:
                impossible=True
            if impossible:
                cuts.append([-D[i,j,h]])
            banned.append(impossible)
        if all(banned): return "single mixed/orthant cut",0
        data.append((i,j,K,banned))
    for tests,cl in templates:
        if all(gram(side,m,n)[0]>=0 for side,m,n in tests):
            cuts.append(cl)

    # Select a proxy p strictly between 3/lambda(dual) and lambda(primal).
    # If proxy p is in [lo,hi]/F then every primal norm is >lo/F and
    # every dual norm is >3F/hi. Opposite-side packing further bounds p.
    def icbrt(x):
        l,h=0,4*F
        while l+1<h:
            m=(l+h)//2
            if m**3<=x:l=m
            else:h=m
        return l
    p_hi=min(isqrt(3*min(U[:N]))+1,
             icbrt(108*r[1]*s[1]*F//19)+1)
    p_lo=max(3*F**2//sqrtup(3*min(U[N:])),
             icbrt(27*19*F*r[0]*s[0]//108))
    if p_lo>=p_hi: return "scalar bounds",0
    ends=[p_lo+(p_hi-p_lo)*i//parts for i in range(parts+1)]
    tests_run=0
    with Solver(name='g3',bootstrap_with=base) as sat:
        sat.append_formula(cuts)
        for lo,hi in zip(ends,ends[1:]):
            if lo>=hi: continue
            P=[lo]*N+[3*F**2//hi]*N
            E=[3*u-p*p for u,p in zip(U,P)]
            if min(E)<=0: continue
            assumes=[]
            for i,j,K,banned in data:
                # A nonnegative weighted sum of the two required projections
                # is bounded by the nuclear norm of its rank-two matrix.
                # Optimizing the weight ratio yields the square-root test.
                lim=P[i]*P[j]-sqrtup(E[i]*E[j])
                mask=[t or k<=lim for t,k in zip(banned,K)]
                if all(mask): break
                assumes.extend(-D[i,j,h] for h in range(4) if mask[h] and not banned[h])
            else:
                sat.conf_budget(3000)
                hit=sat.solve_limited(assumptions=assumes)
                tests_run+=1
                if hit is not False:
                    return ("sign assignment survives" if hit else "SAT budget"),tests_run
    return "all scale slices excluded",tests_run

coarse=[tuple(x*F//32 for x in t) for t in product(range(0,16,4),range(-16,16,4),
               range(0,16,4),range(27,37),range(24,32))]
w=tuple(x*F//32 for x in (4,4,4,1,1))
random.Random(65439).shuffle(coarse)
print("SAT base clauses",len(base),"orthant exclusion templates",len(templates),flush=True)
start=time.monotonic()
counts=Counter()
hard=[]
queries=0
for cell in coarse:
    if time.monotonic()-start>168: break
    reason,k=analyze(cell,w,4)
    counts[reason]+=1; queries+=k
    if reason in ("SAT budget","sign assignment survives"): hard.append(cell)
print("target strictly >3, completed coarse boxes",sum(counts.values()),"of",len(coarse),
      "exact exclusion counts and unresolved counts",dict(counts),"SAT queries",queries,flush=True)

# Compare coarse-box survival with shrinking the same boxes around their
# rational midpoints, without treating a surviving assignment as a lattice.
for shrink,limit in ((8,32),(None,64)):
    local=Counter(); samples={}
    for cell in hard[:limit]:
        if time.monotonic()-start>245: break
        ww=tuple(0 if shrink is None else d//shrink for d in w)
        cc=tuple(x+(d-e)//2 for x,d,e in zip(cell,w,ww))
        reason,k=analyze(cc,ww,12)
        local[reason]+=1
        samples.setdefault(reason,tuple(32*x//F for x in cell))
    print("center point" if shrink is None else "central 1/8 subbox",
          dict(local),"example original lower corners /32",samples,flush=True)
```
