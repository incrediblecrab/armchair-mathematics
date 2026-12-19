```python
from collections import Counter
from functools import lru_cache
from itertools import permutations, product, combinations
from math import prod
import numpy as np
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
def code(p): return prod(int(pr[i]) for i in p)
Z=np.zeros((65537,7),np.int32)
for p in parts(16): Z[code(p)]=[chi(l,p) for l in shapes]
deg=Z[65536].astype(np.int64)
I=tuple(range(16))
def perm(cs):
    g=list(I)
    for q in cs:
        for i,j in zip(q,q[1:]+q[:1]): g[i]=j
    return tuple(g)
def mul(g,h): return tuple(h[i] for i in g)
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
        i=h+int(nz[0]); R[[h,i]]=R[[i,h]]
        row=R[h]*pow(int(R[h,j]),-1,p)%p
        R[h+1:]=(R[h+1:]-R[h+1:,j:j+1]*row)%p
        cols.append(j); h+=1
        if h==len(R): break
    return cols
def run(lens):
    k=sum(lens); m=16-k
    B=[(d,p) for n in range(m+1) for d in weak(n,k) for p in parts(m-n)]
    di={b:i for i,b in enumerate(B)}
    S=list(permutations(range(k))); si={s:i for i,s in enumerate(S)}
    K=[]
    for sh in product(*(range(v) for v in lens)):
        r=[]
        for l,a in zip(lens,sh):
            q=len(r); r.extend(q+(i+a)%l for i in range(l))
        K.append((r,[r.index(i) for i in range(k)]))
    sm=np.array([[si[tuple(r[s[i]] for i in u)] for s in S] for r,u in K])
    dm=np.array([[di[(tuple(d[i] for i in u),p)] for d,p in B] for r,u in K],np.int32)
    rep=sm.min(0); ss=np.unique(rep)
    bpar=np.array([(m-len(p))%2 for d,p in B])
    def parity(s): return sum(x>y for i,x in enumerate(s) for y in s[i+1:])%2
    reps={s:np.flatnonzero((dm[sm[:,s]==s].min(0)==np.arange(len(B))) &
                             (bpar==parity(S[s]))) for s in ss}
    def key(g):
        gap=[]; nex=[]; seen=set(range(k))
        for i in range(k):
            j=g[i]; a=0
            while j>=k: seen.add(j); j=g[j]; a+=1
            gap.append(a); nex.append(j)
        p=[]
        for i in range(k,16):
            if i in seen: continue
            j=i; a=0
            while j not in seen: seen.add(j); j=g[j]; a+=1
            p.append(a)
        h=si[tuple(nex)]; b=di[(tuple(gap),tuple(sorted(p,reverse=True)))]
        return int(rep[h]),int(dm[sm[:,h]==rep[h],b].min())
    cs=[]; j=0
    for l in lens: cs.append(tuple(range(j,j+l))); j+=l
    c=perm(cs)
    prescribed={key(g):-1 for g in forb|{mul(u,c) for u in forb}}
    prescribed.update({key(I):119,key(c):119})
    def masks(s):
        seen=set(); out=[]
        for i in range(k):
            if i in seen: continue
            j=i; mask=0
            while j not in seen: seen.add(j); mask|=1<<j; j=s[j]
            out.append(mask)
        return tuple(sorted(out))
    cy=[masks(s) for s in S]; cp=sorted(set(cy)); ci={p:i for i,p in enumerate(cp)}
    wm=np.zeros((1<<k,len(B)),np.int32); ds=np.array([d for d,p in B]).T
    for u in range(1,1<<k):
        b=u&-u; wm[u]=wm[u^b]+ds[b.bit_length()-1]+1
    rest=np.array([code(p) for d,p in B],np.int64)
    X=np.empty((len(B),len(cp),7),np.int32)
    for j,q in enumerate(cp):
        v=rest.copy()
        for u in q: v*=pr[wm[u]]
        X[:,j,:]=Z[v]
    del wm
    hs=sorted(range(len(S)),key=lambda h:rep[h])
    starts=np.flatnonzero(np.r_[True,np.diff(rep[hs])!=0])
    sizes=np.diff(np.r_[starts,len(hs)])
    gi=np.repeat(np.arange(len(ss)),sizes)
    ih=[tuple(S[h].index(i) for i in range(k)) for h in hs]
    look={s:np.array([ci[cy[si[mul(S[s],u)]]] for u in ih]) for s in ss}
    keys=sorted(prescribed)
    A=np.array([np.add.reduceat(X[b,look[s]],starts,axis=0).ravel() for s,b in keys],np.int64)
    rhs=np.array([prescribed[q] for q in keys],np.int64)
    ix=piv(A.T)
    # Minimum coefficient norm counting each individual translate once.
    # a = W A_ind^t (A_ind W A_ind^t)^-1 rhs_ind, W_h=|K|/|orb(h)|.
    weight=np.repeat(len(K)//sizes,7)
    a0=A[ix].astype(object); wt=weight.astype(object)
    gram=(a0*wt)@a0.T
    dmz=lambda a: DomainMatrix.from_list(a.tolist(),ZZ)
    y,den=dmz(gram).solve_den(dmz(rhs[ix,None]),method="rref")
    yn=np.array([int(t[0]) for t in y.to_list()],object)
    an=wt*(a0.T@yn); den=int(den)
    if den<0: den=-den; an=-an
    assert np.all(A.astype(object)@an==den*rhs.astype(object))
    print("branch",lens,"exact pin rank",len(ix),"denominator bits",den.bit_length(),
          "even orbits to scan",sum(map(len,reps.values())),flush=True)
    # Evaluate *all* bounds using fixed-point integers and a rigorous rounding
    # allowance |chi_l(g)|<=degree_l. Fall back to big integers at the boundary.
    an=an.reshape(-1,7)
    Q=1<<42
    while True:
        ap=np.array([[int(v*Q//den) for v in row] for row in an],np.int64)
        maxsum=sum(int(sizes[i])*sum(abs(int(x))*int(d) for x,d in zip(row,deg))
                   for i,row in enumerate(ap))
        if maxsum<2**62 and 120*Q<2**62: break
        Q//=2
        assert Q>0
    error=len(S)*sum(map(int,deg))
    neg=over=exact=other=0; low=120*Q; high=-120*Q; witness=None
    for s in ss:
        h=reps[s]
        h=h[~np.isin(h,[b for t,b in keys if s==t])]
        if not len(h): continue
        ca=np.zeros((len(cp),7),np.int64)
        np.add.at(ca,look[s],ap[gi])
        v=X[h].reshape(len(h),-1)@ca.ravel()+Q
        low=min(low,int(v.min())); high=max(high,int(v.max()))
        neg+=int(np.sum(v < -error)); over+=int(np.sum(v >120*Q+error))
        amb=(abs(v)<=error)|(abs(v-120*Q)<=error)
        if amb.any():
            ea=np.zeros((len(cp),7),object)
            np.add.at(ea,look[s],an[gi])
            for b in h[amb]:
                t=den+sum(int(x)*a for x,a in zip(X[b].ravel(),ea.ravel()) if a)
                neg+=int(t<0); over+=int(t>120*den); exact+=1
        if witness is None and np.any(v < -error):
            b=h[np.argmin(v)]
            witness=(S[s],B[b],int(v.min())+error,Q)
        other+=len(h)
    print("nonprescribed checked",other,"exact negative, above one",neg,over,
          "big-integer boundary checks",exact,"Q",Q,"rounding bound",error,
          "range of scaled approximate 120*f numerators",(low,high),
          "negative certificate (s,(gaps,rest),upper numerator,Q)",witness,flush=True)
for ls in [(5,), (4,2)]: run(ls)
```
