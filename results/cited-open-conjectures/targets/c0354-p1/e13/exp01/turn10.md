```python
from functools import cache
from fractions import Fraction as F
from math import comb, prod
from pathlib import Path
import tempfile, gzip, json, time
import numpy as np
from scipy.optimize import linprog, milp, Bounds, LinearConstraint
from scipy.sparse import coo_matrix, vstack, csr_matrix

# In a saturated shifted zero-top family, slices from DIFFERENT fixed
# patterns cannot choose their traces independently. Moving a retained 1
# into an omitted prefix position forces its lower shadow into a sibling
# slice; moving a suffix 1 into a retained zero forces the upper shadow.
start = time.monotonic()
out = Path(tempfile.mkdtemp(prefix="sibling-slices17-"))
D,P,Q,N = 17,4,4,25
B = 1260872

@cache
def C(n,k):
    return comb(n,k) if 0 <= k <= n else 0

@cache
def L(n,k):
    return sum(C(n,i) for i in range(k+1))

@cache
def K(n,t):
    if t == 0: return 1 << n
    r,e = divmod(n-t,2)
    return (1 << e)*L(t+2*r,r)

@cache
def benchmark(d,p,q):
    if min(p,q)==0: return K(d+p+q,max(p,q))
    s=d//2
    return 2*max(L(p+2*r,r)*L(q+2*s-2*r,s-r) for r in range(s+1))

def U(d,p,q):
    return independent(d,min(p,q),max(p,q))

@cache
def independent(d,p,q):
    n=d+p+q
    if not p: return K(n,q)
    if p==1: return K(n-1,q)
    s=d//2
    base=benchmark(d,p,q)
    single=base
    for r in range(max(0,s-q),min(s,p)+1):
        for x,y,i,t in ((p+2*r,q+2*(s-r)+1,r,s-r),
                        (q+2*(s-r),p+2*r+1,s-r,r)):
            single=max(single,L(x,i)*L(y,t)+sum(
                max(C(x-1,j-1)*C(y,t+1),C(x,j)*C(y-1,t)) for j in range(i+1)))
    box=sum(C(p,a)*C(q,b)*U(d-2*a-2*b,2*a,2*b)
            for a in range(min(s,p)+1) for b in range(min(q,s-a-1)+1))
    ub=min(max(single,box),K(n,p+q),(K(n,p)*K(n,q)) >> n)
    if d>=3 and ub>base:
        ub=min(ub,U(d,p-1,q)+U(d-2,p+1,q),U(d,p,q-1)+U(d-2,p,q+1))
    assert ub>=base
    return ub

@cache
def uniform(n,p,q,k):
    if not p<=k<=n-q: return 0
    t=max(p,2*k-n+q)
    if t<=max(0,2*k-n): return C(n,k)
    return max(sum(C(t+2*r,i)*C(n-t-2*r,k-i)
                   for i in range(t+r,min(k,t+2*r)+1))
               for r in range(min(k-t,(n-t)//2)+1))

@cache
def growth(m,k,t,j,h):
    if not j: return F(1)
    assert 0<j<=k and h>0
    # Lovasz-Kruskal-Katona. Round the real top x UP to a multiple
    # of 1/64 by an exact binomial comparison, then use the decreasing
    # ratio binom(x,k-j)/binom(x,k).
    lo,hi=64*(k-1),64*m
    target=h*prod(range(1,k+1))*64**k
    while lo+1<hi:
        mid=(lo+hi)//2
        if prod(mid-64*i for i in range(k))>=target: hi=mid
        else: lo=mid
    kk=F(prod((k-i)*64 for i in range(j)),
         prod(hi-64*k+64*i for i in range(1,j+1)))
    g=min(j,t)
    kat=(F(C(2*k-t,k-g),C(2*k-t,k))
         *F(C(m,k-j),C(m,k-g)))
    # Round the coefficient DOWN; keeps row integers small.
    exact=max(kk,kat)
    return F((exact*65536).__floor__(),65536)

ids=np.arange(1<<D,dtype=np.int32)
rank=np.zeros(len(ids),dtype=np.int16); peak=rank.copy()
pre=[rank.copy()]
for j in range(1,D+1):
    rank+=(ids>>(j-1))&1
    np.maximum(peak,2*rank-j,out=peak)
    pre.append(rank.copy())

cells=[]; cap=[]; w=[]; incumbent=[]
for a in range(5):
    for b in range(5):
        if a+b>=8: continue
        good=(peak>=2*a)&(peak>=2*rank+2*b-D)
        h=np.bincount(rank[good],minlength=D+1)
        pm=(pre[8]>=4+a)&(rank-pre[9]<=4-b)
        ph=np.bincount(rank[pm],minlength=D+1)
        for k in range(D+1):
            bound=min(int(h[k]),uniform(D,2*a,2*b,k))
            if bound:
                cells.append((a,b,k)); cap.append(bound)
                w.append(C(P,a)*C(Q,b)); incumbent.append(int(ph[k]))
assert sum(z*t for z,t in zip(w,incumbent))==B-2

def experiment(floor):
    rows=[]; rhs=[]; tags=[]; kinds={}
    def add(tag,parts,h):
        g={}
        for mult,group in parts:
            for i,z in group:
                g[i]=g.get(i,0)+mult*z
        row=[(i,z) for i,z in g.items() if z]
        if sum(z*cap[i] for i,z in row if z>0)<=h: return
        assert sum(z*incumbent[i] for i,z in row)<=h,(tag,h)
        rows.append(row); rhs.append(h); tags.append(tag)
        kinds[tag[0]]=kinds.get(tag[0],0)+1
    for i in range(P+1):
        for j in range(Q+1):
            m=N-i-j
            allgroups={}
            rk={}
            for u in range(i+1):
                for v in range(j+1):
                    p,q=P-i+2*u,Q-j+2*v
                    sg={}
                    for l,(a,b,k) in enumerate(cells):
                        z=C(P-i,a-u)*C(Q-j,b-v)
                        if z:
                            lev=P-a+k+b-i+u-v
                            sg.setdefault(lev,[]).append((l,z))
                    if not sg: continue
                    d=m-p-q
                    total=(benchmark if floor else U)(d,p,q) if i+j else 1<<m
                    if i+j:
                        add(("slice",i,j,u,v),[(1,g) for g in sg.values()],total)
                    for k,g in sg.items():
                        key=(u,v,k)
                        allgroups[key]=g
                        rk[key]=min(total,uniform(m,p,q,k),sum(cap[l]*z for l,z in g))
                        add(("rank",i,j,u,v,k),[(1,g)],rk[key])
            for (u,v,k),g in allgroups.items():
                p,q=P-i+2*u,Q-j+2*v
                h=rk[u,v,k]
                if not h: continue
                for flip,num in ((0,u),(1,v)):
                    k0=k if not flip else m-k
                    t=max(p,2*k-m+q) if not flip else max(q,m-2*k+p)
                    for change in range(1,num+1):
                        for jmp in range(min(change,k0)+1):
                            dest=(u-change,v,k-jmp) if not flip else (u,v-change,k+jmp)
                            mult=growth(m,k0,t,jmp,h)
                            bg=allgroups.get(dest,[])
                            add(("transfer",i,j,u,v,k,flip,change,jmp),
                                [(mult.numerator,g),(-mult.denominator,bg)],0)
            # Full-block sibling patterns also have direct cross-intersection
            # and cross-union bounds. An excluded shadow is disjoint from
            # every selected trace at the destination rank.
            if (i,j)!=(P,Q): continue
            for (a,b,k),g in allgroups.items():
                if not rk[a,b,k]: continue
                for (c,f,l),bg in allgroups.items():
                    if not rk[c,f,l]: continue
                    alpha=F(0)
                    for k0,l0,p0,q0 in ((k,l,a+c,b+f),(m-k,m-l,b+f,a+c)):
                        hcross=max(p0,k0+l0-m+q0)
                        if hcross<=max(0,k0+l0-m): continue
                        if hcross>min(k0,l0):
                            # Levels cannot coexist, but the linear
                            # shadow formula below requires j<=k0.
                            continue
                        t=(max(2*a,2*k-m+2*b) if k0==k
                           else max(2*b,m-2*k+2*a))
                        jmp=hcross-1
                        ratio=growth(m,k0,t,jmp,rk[a,b,k])
                        ratio*=F(C(m,l0),C(m,k0-jmp))
                        alpha=max(alpha,ratio)
                    if alpha and alpha*rk[a,b,k]+rk[c,f,l]>C(m,l):
                        add(("cross",a,b,k,c,f,l),
                            [(alpha.numerator,g),(alpha.denominator,bg)],
                            alpha.denominator*C(m,l))
    rr=[];cc=[];dd=[];scl=[]
    for r,(g,h) in enumerate(zip(rows,rhs)):
        scale=max([1,h]+[abs(z)*cap[i] for i,z in g])
        scl.append(scale)
        for i,z in g:
            rr.append(r);cc.append(i);dd.append(z*cap[i]/scale)
    A=coo_matrix((dd,(rr,cc)),shape=(len(rows),len(cells))).tocsr()
    hh=np.array([h/s for h,s in zip(rhs,scl)])
    cost=np.asarray(w)*cap/B
    print("System",("product-floor" if floor else "certified"),kinds,flush=True)
    res=linprog(-cost,A_ub=A,b_ub=hh,bounds=(0,1),method="highs-ds",
                options={"time_limit":65})
    if not res.success:
        print("LP not certified:",res.message,flush=True)
        return
    cover=[F(0)]*len(w); obj=F(0); dual=[]
    for r,y in enumerate(-res.ineqlin.marginals):
        if y<=0: continue
        f=F(float(y)*B).limit_denominator(10**7)/scl[r]
        dual.append((tags[r],str(f)))
        obj+=f*rhs[r]
        for i,z in rows[r]: cover[i]+=f*z
    box=[max(F(0),wi-yi) for wi,yi in zip(w,cover)]
    obj+=sum(c*f for c,f in zip(cap,box))
    def feasible(x):
        return (all(0<=v<=c for v,c in zip(x,cap)) and
                all(sum(z*x[i] for i,z in g)<=h for g,h in zip(rows,rhs)))
    xf=[F(float(t)*c).limit_denominator(10**7) for t,c in zip(res.x,cap)]
    primal=sum(v*z for v,z in zip(xf,w)) if feasible(xf) else None
    xi=[int(round(float(t*c))) for t,c in zip(res.x,cap)]
    valid=feasible(xi) and sum(v*z for v,z in zip(xi,w))>B
    if floor and not valid and obj>=B+1 and time.monotonic()-start<180:
        # Keep rows in count units; exact recheck after MILP.
        Aint=A.multiply((1/np.asarray(cap))[None,:]).tocsr()
        lim=LinearConstraint(vstack([Aint,csr_matrix([-np.asarray(w)/B])]),
                             -np.inf,np.r_[hh,-(B+1)/B])
        ans=milp(-np.asarray(w,dtype=float)/B,integrality=np.ones(len(w)),
                 bounds=Bounds(np.zeros(len(w)),cap),constraints=lim,
                 options={"time_limit":35,"mip_rel_gap":0.001})
        if ans.x is not None:
            xi=[int(round(z)) for z in ans.x]
            valid=feasible(xi) and sum(v*z for v,z in zip(xi,w))>B
    value=sum(v*z for v,z in zip(xi,w)) if valid else None
    print("Exact upper floor",int(obj),"gap",int(obj)-B,
          "exact rational primal",str(primal) if primal is not None else "not recovered",
          "integer count witness (NOT family)",value,"dual terms",len(dual),flush=True)
    with gzip.open(out/("floor.json.gz" if floor else "independent.json.gz"),"wt") as f:
        json.dump({"cells":cells,"dual":dual,"box":[str(z) for z in box],
                   "bound":str(obj),"primal":None if primal is None else list(map(str,xf)),
                   "integer_counts":xi if valid else None},f,separators=(",",":"))

experiment(False)
experiment(True)
print("Certificate directory",str(out),"seconds",round(time.monotonic()-start,1),flush=True)
```
