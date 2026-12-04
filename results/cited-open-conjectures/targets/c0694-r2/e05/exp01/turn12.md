```python
from collections import Counter
from functools import lru_cache, reduce
from itertools import combinations, permutations, product
from math import gcd
from random import Random
import numpy as np
from sympy import ZZ, factorint
from sympy.polys.matrices import DomainMatrix

I=tuple(range(16))
def mul(g,h): return tuple(h[i] for i in g)
def perm(cs):
    g=list(I)
    for q in cs:
        for i,j in zip(q,q[1:]+q[:1]): g[i]=j
    return tuple(g)
def typ(g):
    seen=set(); ls=[]
    for i in range(len(g)):
        if i in seen: continue
        j=i; a=0
        while j not in seen:
            seen.add(j); j=g[j]; a+=1
        ls.append(a)
    return tuple(sorted(ls,reverse=True))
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
@lru_cache(None)
def chars(mu): return [chi(l,mu) for l in shapes]
T=[perm([q]) for q in combinations(I,2)]
forb={mul(t,u) for j,t in enumerate(T) for u in T[:j]}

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

def pinfo(A,b,p,maxexp=12):
    # Compute the p-primary exponents of the column lattice in independent
    # row coordinates, and the denominator exponent actually needed by b.
    q=p**maxexp
    big=q*q*max(A.shape)>=2**62
    R=np.c_[A,b].astype(object if big else np.int64)%q
    h=0; active=np.ones(A.shape[1],bool); exps=[]
    scale=0
    for e in range(maxexp):
        for j in np.flatnonzero(active):
            nz=np.flatnonzero(R[h:,j]%p)
            if not len(nz): continue
            i=h+int(nz[0]); R[[i,h]]=R[[h,i]]
            row=R[h]*pow(int(R[h,j]),-1,q)%q
            idx=np.flatnonzero(R[h+1:,j])+h+1
            if len(idx): R[idx]=(R[idx]-R[idx,j,None]*row)%q
            active[j]=False; exps.append(e); h+=1
            if h==len(R): return Counter(exps),scale
        assert np.all(R[h:,:-1]%p==0)
        if np.any(R[h:,-1]%p):
            scale+=1
            R[h:,-1]=R[h:,-1]*p%q
        R[h:]//=p; q//=p
    return Counter(exps),None

def run(lens):
    k=sum(lens); offset=0; cs=[]
    for l in lens:
        cs.append(tuple(range(offset,offset+l))); offset+=l
    c=perm(cs)
    K=[]
    for sh in product(*(range(v) for v in lens)):
        r=list(range(k))
        for q,a in zip(cs,sh):
            for i,j in enumerate(q): r[j]=q[(i+a)%len(q)]
        K.append((r,[r.index(i) for i in range(k)]))
    def key(g):
        s=[]; d=[]; seen=set(range(k))
        for i in range(k):
            j=g[i]; a=0
            while j>=k: seen.add(j); j=g[j]; a+=1
            s.append(j); d.append(a)
        rest=[]
        for i in range(k,16):
            if i in seen: continue
            a=0; j=i
            while j not in seen: seen.add(j); j=g[j]; a+=1
            rest.append(a)
        return min((tuple(r[s[i]] for i in u),tuple(d[i] for i in u)) for r,u in K),tuple(sorted(rest))
    F={}
    for g in sorted(forb|{mul(u,c) for u in forb}|{I,c}):
        F.setdefault(key(g),g)
    groups={}
    for s in permutations(range(k)):
        g=s+I[k:]
        groups.setdefault(key(g),[]).append(tuple(g.index(i) for i in I))
    def feature(g):
        return np.concatenate([np.sum([chars(typ(mul(g,h))) for h in hs],axis=0)
                               for hs in groups.values()])
    A=np.array([feature(g) for g in F.values()],np.int64)
    b=np.array([119 if g in (I,c) else -1 for g in F.values()],np.int64)
    rr=piv(A.T); a=A[rr]; target=b[rr]
    dm=lambda x:DomainMatrix.from_list(x.tolist(),ZZ)
    rng=Random(814+k); den_gcd=0
    for it in range(7):
        order=list(range(A.shape[1]))
        if it: rng.shuffle(order)
        ix=[order[j] for j in piv(a[:,order])]
        y,d=dm(a[:,ix]).solve_den(dm(target[:,None]),method="rref")
        yn=np.array([int(t[0]) for t in y.to_list()],object); d=int(d)
        assert np.all(A[:,ix].astype(object)@yn==b.astype(object)*d)
        minimal=abs(d)//reduce(gcd,(int(v) for v in yn),abs(d))
        den_gcd=gcd(den_gcd,minimal)
        print(lens,"minor",it,"coefficient denominator bits",minimal.bit_length(),
              "gcd bits",den_gcd.bit_length(),flush=True)
    fac=factorint(den_gcd) if den_gcd.bit_length()<110 else {"unfactored":den_gcd}
    print(lens,"exact rank",len(rr),"Bezout denominator for simultaneous pin interpolation",
          den_gcd,fac,flush=True)
    for p in (2,3,5,7,11,13):
        exps,scale=pinfo(a,target,p,9 if p<7 else 5)
        print(lens,"prime",p,"pin row invariant factor valuations",sorted(exps.items()),
              "least p-denominator exponent for exact pins",scale,flush=True)

for ls in [(5,), (4,2)]: run(ls)
```
