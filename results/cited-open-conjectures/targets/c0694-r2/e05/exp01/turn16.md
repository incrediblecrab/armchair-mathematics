```python
import os
for v in ("OPENBLAS_NUM_THREADS","OMP_NUM_THREADS","MKL_NUM_THREADS"):
    os.environ[v]="1"
from collections import Counter
from functools import lru_cache
from itertools import permutations, product, combinations
from math import factorial, prod, lcm
import numpy as np
from scipy.linalg import solve
from scipy.optimize import milp, Bounds, LinearConstraint
from scipy.sparse import csr_matrix
from sympy import ZZ
from sympy.polys.matrices import DomainMatrix

@lru_cache(None)
def parts(n,m=16):
    return ((),) if not n else tuple((a,)+q for a in range(min(n,m),0,-1) for q in parts(n-a,a))
@lru_cache(None)
def chi(lam,mu):
    if not mu: return int(not lam)
    B={(lam[i] if i<len(lam) else 0)+15-i for i in range(16)}
    ans=0
    for b in B:
        a=b-mu[0]
        if a<0 or a in B: continue
        nb=sorted((B-{b})|{a},reverse=True)
        nu=tuple(x for i,v in enumerate(nb) if (x:=v-15+i)>0)
        ans+=(-1)**sum(a<v<b for v in B)*chi(nu,mu[1:])
    return ans
shapes=[(8,2,1,1,1,1,1,1),(7,3,2,1,1,1,1),(7,2,2,2,2,1),
        (6,4,2,2,1,1),(6,3,3,2,2),(5,5,2,2,2),(4,4,4,4)]
pr=np.array([1,2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53],np.int64)
Z=np.zeros((65537,7),np.int32)
for q in parts(16):
    Z[prod(int(pr[i]) for i in q)]=[chi(l,q) for l in shapes]
deg=Z[65536].astype(np.int64)
I=tuple(range(16))
def mul(g,h): return tuple(h[i] for i in g)
def perm(cs):
    g=list(I)
    for q in cs:
        for i,j in zip(q,q[1:]+q[:1]): g[i]=j
    return tuple(g)
T=[perm([q]) for q in combinations(I,2)]
forb={mul(t,u) for j,t in enumerate(T) for u in T[:j]}
def weak(n,k):
    if k==1: yield (n,)
    else:
        for a in range(n+1):
            for d in weak(n-a,k-1): yield (a,)+d
def piv(A,p=1000003):
    R=A%p; h=0; cols=[]
    for j in range(R.shape[1]):
        nz=np.flatnonzero(R[h:,j])
        if not len(nz): continue
        i=h+int(nz[0]); R[[i,h]]=R[[h,i]]
        row=R[h]*pow(int(R[h,j]),-1,p)%p
        R[h+1:]=(R[h+1:]-R[h+1:,j:j+1]*row)%p
        cols.append(j); h+=1
        if h==len(R): break
    return cols

def run(lens,cap):
    k=sum(lens); m=16-k
    B=[(d,q) for n in range(m+1) for d in weak(n,k) for q in parts(m-n)]
    di={b:i for i,b in enumerate(B)}
    S=list(permutations(range(k))); si={s:i for i,s in enumerate(S)}
    K=[]
    for sh in product(*(range(v) for v in lens)):
        r=[]
        for l,a in zip(lens,sh):
            j=len(r); r.extend(j+(i+a)%l for i in range(l))
        K.append((r,[r.index(i) for i in range(k)]))
    sm=np.array([[si[tuple(r[s[i]] for i in u)] for s in S] for r,u in K])
    dm=np.array([[di[(tuple(d[i] for i in u),q)] for d,q in B] for r,u in K],np.int32)
    rep=sm.min(0); ss=np.unique(rep)
    bpar=np.array([(m-len(q))%2 for d,q in B])
    def parity(s): return sum(x>y for i,x in enumerate(s) for y in s[i+1:])%2
    reps={s:np.flatnonzero((dm[sm[:,s]==s].min(0)==np.arange(len(B))) &
                            (bpar==parity(S[s]))) for s in ss}
    def key(g):
        gap=[]; nex=[]; seen=set(range(k))
        for i in range(k):
            j=g[i]; a=0
            while j>=k: seen.add(j); j=g[j]; a+=1
            gap.append(a); nex.append(j)
        rest=[]
        for i in range(k,16):
            if i in seen: continue
            j=i; a=0
            while j not in seen: seen.add(j); j=g[j]; a+=1
            rest.append(a)
        h=si[tuple(nex)]; b=di[(tuple(gap),tuple(sorted(rest,reverse=True)))]
        return int(rep[h]),int(dm[sm[:,h]==rep[h],b].min())
    cs=[]; j=0
    for l in lens:
        cs.append(tuple(range(j,j+l))); j+=l
    c=perm(cs)
    pin={key(g):-1 for g in forb|{mul(u,c) for u in forb}}
    pin.update({key(I):119,key(c):119})
    base=np.array([factorial(m)//prod(l**v*factorial(v) for l,v in Counter(q).items())
                   for d,q in B],np.int64)
    sizes={s:base[h]*len(K)//(dm[sm[:,s]==s][:,h]==h).sum(0) for s,h in reps.items()}
    def masks(s):
        seen=set(); out=[]
        for i in range(k):
            if i in seen: continue
            j=i; mask=0
            while j not in seen: seen.add(j); mask|=1<<j; j=s[j]
            out.append(mask)
        return tuple(sorted(out))
    cy=[masks(s) for s in S]; cp=sorted(set(cy)); ci={q:i for i,q in enumerate(cp)}
    wm=np.zeros((1<<k,len(B)),np.int32); ds=np.array([d for d,q in B]).T
    for u in range(1,1<<k):
        b=u&-u; wm[u]=wm[u^b]+ds[b.bit_length()-1]+1
    rest=np.array([prod(int(pr[i]) for i in q) for d,q in B],np.int64)
    X=np.empty((len(B),len(cp),7),np.int32)
    for j,q in enumerate(cp):
        v=rest.copy()
        for u in q: v*=pr[wm[u]]
        X[:,j,:]=Z[v]
    hs=sorted(range(len(S)),key=lambda h:rep[h])
    starts=np.flatnonzero(np.r_[True,np.diff(rep[hs])!=0])
    orb=np.diff(np.r_[starts,len(hs)]); gi=np.repeat(np.arange(len(ss)),orb)
    weight=np.repeat(len(K)//orb,7)
    ih=[tuple(S[h].index(i) for i in range(k)) for h in hs]
    look={s:np.array([ci[cy[si[mul(S[s],u)]]] for u in ih]) for s in ss}
    @lru_cache(None)
    def feat(s,b): return np.add.reduceat(X[b,look[s]],starts,axis=0).ravel()
    small={(int(s),int(b)):int(v) for s,h in reps.items() for b,v in zip(h,sizes[s]) if v<=cap}
    anchor=dict(pin)
    for q,v in small.items():
        if v<=39: anchor.setdefault(q,-1)
    keys=sorted(anchor)
    free=sorted(set(small)-set(anchor))
    ab=np.array([feat(*q) for q in keys],np.int64)
    rb=np.array([anchor[q] for q in keys])
    A=np.vstack([ab,[feat(*q) for q in free]]).astype(np.int64)
    w=np.array([small[q] for q in free])
    nf=len(free)
    rr=piv(A.T)
    aa=A[rr].astype(float)
    # Minimum-norm interpolant is affine-linear in the small integer counts.
    # Eliminate every real coefficient before solving the bounded integer problem.
    rhs=np.r_[rb,-np.ones(nf,dtype=int)]
    rrhs=np.zeros((len(rhs),nf+1))
    rrhs[:,0]=rhs
    rrhs[len(keys):,1:]=np.diag(120./w)
    affine=weight[:,None]*(aa.T@solve((aa*weight)@aa.T,rrhs[rr],assume_a="pos"))
    dep=A@affine-rrhs
    dep=dep[np.max(abs(dep),axis=1)>1.e-7]
    L=[a[1:] for a in dep]; lo=[-a[0]-1.e-7 for a in dep]; hi=[-a[0]+1.e-7 for a in dep]
    cuts=set()
    for step in range(15):
        cons=LinearConstraint(csr_matrix(np.array(L)),lo,hi) if len(L) else None
        sol=milp(1+np.arange(nf)/(10*nf),integrality=np.ones(nf),
                 bounds=Bounds(np.zeros(nf),np.minimum(w,np.ceil(4*w/120))),
                 constraints=cons,options={"time_limit":12.,"mip_rel_gap":1.0})
        if sol.x is None:
            print(lens,cap,"small integer min-norm family unresolved",step,sol.message,flush=True)
            return
        x=np.rint(sol.x).astype(np.int64)
        cf=(affine@np.r_[1,x]).reshape(-1,7)
        new=[]
        for s,h in reps.items():
            ca=np.zeros((len(cp),7)); np.add.at(ca,look[s],cf[gi])
            for j in range(0,len(h),768):
                u=h[j:j+768]
                y=X[u].reshape(len(u),-1)@ca.ravel()+1
                new.extend((int(s),int(b)) for b in u[(y < -1e-6)|(y>120.000001)])
        if not new: break
        if set(new)&cuts or set(new)&(set(keys)|set(free)):
            print(lens,cap,"numerical separation failed",flush=True); return
        cuts.update(new)
        for q in new:
            a=feat(*q)@affine
            L.append(a[1:]); lo.append(-a[0]-1+1e-5); hi.append(119-a[0]-1e-5)
        print(lens,cap,"integer pattern iteration",step+1,"new cuts",len(new),flush=True)
    else:
        print(lens,cap,"round limit"); return
    D=lcm(*map(int,w))
    t=np.r_[rb*D,120*x*(D//w)-D]
    dmz=lambda u:DomainMatrix.from_list(u.tolist(),ZZ)
    a=A[rr].astype(object); wt=weight.astype(object)
    y,den=dmz((a*wt)@a.T).solve_den(dmz(t[rr,None]),method="rref")
    yn=np.array([int(t[0]) for t in y.to_list()],object)
    an=wt*(a.T@yn); den=int(den)
    if den<0: den=-den; an=-an
    assert np.all(A.astype(object)@an==den*t.astype(object))
    den*=D
    Q=1<<40; an=an.reshape(-1,7)
    ap=np.array([[int(t*Q//den) for t in row] for row in an],np.int64)
    mx=sum(int(orb[i])*sum(abs(int(x))*int(d) for x,d in zip(row,deg))
           for i,row in enumerate(ap))
    assert mx+120*Q<2**62
    err=len(S)*sum(map(int,deg)); excluded=set(keys)|set(free)
    n=viol=amb=0
    for s,h in reps.items():
        ca=np.zeros((len(cp),7),np.int64); np.add.at(ca,look[s],ap[gi])
        h=h[~np.isin(h,[b for t,b in excluded if s==t])]
        for j in range(0,len(h),768):
            u=h[j:j+768]; yy=X[u].reshape(len(u),-1)@ca.ravel()+Q
            viol+=int(np.sum((yy < -err)|(yy>120*Q+err)))
            for b in u[(abs(yy)<=err)|(abs(yy-120*Q)<=err)]:
                t=den+feat(s,int(b)).astype(object)@an.ravel()
                viol+=int(t<0 or t>120*den); amb+=1
            n+=len(u)
    assert n+len(excluded)==sum(map(len,reps.values()))
    print(lens,cap,"integral small orbits",len(small),"nonzero unpinned counts",
          [(S[s],B[b],int(xi)) for (s,b),xi in zip(free,x) if xi],
          "exact interpolation rank",len(rr),"noninterpolated checked",n,
          "exact bound violations",viol,"ambiguous checked exactly",amb,flush=True)
for ls in [(5,),(4,2)]:
    run(ls,60)
```
