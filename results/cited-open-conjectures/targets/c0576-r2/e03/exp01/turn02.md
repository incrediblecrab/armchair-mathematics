```python
from itertools import combinations, product
from fractions import Fraction
from functools import lru_cache
from math import lcm
from collections import Counter
import numpy as np
from scipy.optimize import linprog

E, T = frozenset(range(2,12)), frozenset(range(2,8))
K, J = frozenset((8,9)), frozenset((2,8,10))
def span(S):
    U = {0}
    for x in S:
        U |= {y ^ x for y in U}
    return frozenset(U)
def rank(S): return len(span(S)).bit_length()-1
def key(S): return tuple(sorted(S))
def tau(S): return frozenset(x ^ int(bool(x&4)) for x in S)
def orb(fs):
    return [tuple(sorted({f,tau(f)},key=key)) for f in fs if key(f)<=key(tau(f))]
F = [f for k in range(5) for f in sorted({span(s)&E for s in combinations(E,k) if rank(s)==k},key=key)]
ix = {f:j for j,f in enumerate(F)}
L = [f for f in F if rank(f)==2]
H = [f for f in F if rank(f)==3]
I = [f for f in L if f<=T]
X = [f for f in L if not f<=T]
P = [f for f in H if f!=T]
O = orb(I)
imap = [next(j for j,u in enumerate(O) if i in u) for i in I]
parent = [I.index(p&T) for p in P]
above = np.array([[j for j,p in enumerate(P) if x<p] for x in X])
see = np.array([[int(any(P[j]&T==i for j in js)) for i in I] for js in above])
assert above.shape==(22,3) and np.all(see.sum(axis=1)==3)
kx,jx = X.index(K),X.index(J)
def inds(fs): return [ix[f] for f in fs]
eye = np.eye(len(F),dtype=np.int16)
intervals, cuts = [],set()
def cut(v):
    v=v.copy()
    v[:11]=0  # empty flat and the ten singleton heights
    if np.any(v): cuts.add(tuple(map(int,v)))
for A in F:
    for B in F:
        if not A<B or rank(B)-rank(A)<2: continue
        U=[f for f in F if A<f<B and rank(f)==rank(A)+1]
        G=[f for f in F if A<f<B and f not in U]
        M=np.array([[int(u<g) for u in U] for g in G],dtype=np.int16).reshape(len(G),len(U))
        low=eye[inds(U)]-eye[ix[A]]
        base=eye[ix[B]]-eye[ix[A]]-low.sum(axis=0)
        cut(base)
        if G:
            ds=eye[inds(G)]-eye[ix[A]]-M@low
            for v in ds: cut(base-v)
            for i,j in combinations(range(len(G)),2):
                if not np.any(M[i]&M[j]): cut(base-ds[i]-ds[j])
            intervals.append((ix[A],ix[B],inds(U),inds(G),M))
cuts=np.array(sorted(cuts),dtype=np.int16)
intervals.sort(key=lambda t:(len(t[3]),len(t[2])))
def scaled(v):
    f=[Fraction(float(x)).limit_denominator(10000) for x in v]
    t=lcm(*(x.denominator for x in f))
    return t,np.array([int(x*t) for x in f],dtype=np.int64)
@lru_cache(None)
def optimum(n,raw):
    M=intervals[n][4].astype(np.int64)
    r=np.array(raw,dtype=np.int64)
    lp=linprog(np.ones(M.shape[1]),A_ub=-M,b_ub=-r,bounds=(0,None),method="highs")
    assert lp.success
    t,w=scaled(lp.x)
    s,y=scaled(-lp.ineqlin.marginals)
    assert np.all(w>=0) and np.all(M@w>=t*r)
    assert np.all(y>=0) and np.all(y@M<=s)
    assert int(w.sum())*s==int(y@r)*t
    return Fraction(int(w.sum()),t)
def bad_interval(z):
    for n,(A,B,U,G,M) in enumerate(intervals):
        v=z[U]-z[A]
        budget=int(z[B]-z[A]-v.sum())
        raw=z[G]-z[A]-M@v
        # An integral feasible cover costs at most the sum of positive demands.
        if int(raw.clip(min=0).sum())<=budget: continue
        opt=optimum(n,tuple(map(int,raw)))
        if opt>budget: return (key(F[A]),key(F[B]),str(opt),budget)
    return None

choices=[]
for u in O:
    p0=[p for p in P if p&T==u[0]]
    opts=[]
    for v in product(range(3),repeat=len(p0)):
        if sum(v)>2: continue
        e=dict(zip(p0,v))
        if len(u)>1: e.update({tau(p):t for p,t in zip(p0,v)})
        if any(e[p]<int(K<p) or e[p]<2*int(J<p) for p in e): continue
        opts.append(e)
    choices.append(opts)
eall=[]
for pieces in product(*choices):
    es={p:t for piece in pieces for p,t in piece.items()}
    eall.append(np.array([es[p] for p in P],dtype=np.int16))
def c2(x): return x*(x-1)//2
def c3(x): return x*(x-1)*(x-2)//6
tab=np.array([c2(x) for x in range(-22,30)],dtype=np.int16)
def direct(z):
    a=int(z[ix[E]])
    b={p:int(z[ix[p]]) for p in H}
    V=a**3-sum(t**3 for t in b.values())
    Q=c3(a-1)-sum(c3(t) for t in b.values())
    chi=-c3(a-1)+sum(sum((j-1)*(j-2)//2 for j in range(1,t+1)) for t in b.values())
    for l in L:
        bs=[t for p,t in b.items() if l<p]
        B,k,c=sum(bs),len(bs),int(z[ix[l]])
        V-=3*(a-B)*c*c+2*(k-1)*c**3
        Q+=(1-a+B)*c2(c)-2*(k-1)*c3(c+1)
        chi+=sum((1-j)*(1-a+B+j*(1-k)) for j in range(1,c+1))
    assert Q==-chi
    return V,Q
print("increment choices",len(eall),"necessary integer cuts",len(cuts),flush=True)
for h in (4,5,6):
    a=h+2
    C=np.array(list(product(range(h+1),repeat=len(O))),dtype=np.int16)[:,imap]
    keep=np.ones(len(C),dtype=bool)
    for p in T: keep &= C[:,[j for j,i in enumerate(I) if p in i]].sum(axis=1)<=h
    pairs=[j for j,i in enumerate(I) if len(i)==2]
    keep &= C[:,pairs].sum(axis=1)<=h
    C=C[keep]
    counts=Counter()
    hist=Counter()
    failed=Counter()
    examples={}
    for e in eall:
        b=C[:,parent]+e
        cap=e[above].min(axis=1)
        lb=np.maximum(0,(b[:,above].sum(axis=2)-a+1)//2)
        ok=(b.max(axis=1)<=h)&(lb<=cap).all(axis=1)&(lb[:,kx]<=1)
        if not ok.any(): continue
        cc,bb,lb=C[ok],b[ok],lb[ok]
        lb[:,kx]=1
        delta=np.array([int(any(e[j]==2 for j in range(len(P)) if parent[j]==i)) for i in range(len(I))])
        optional=[u for u in orb(X) if J not in u and K not in u and all(cap[X.index(x)]==2 for x in u)]
        for bits in product(range(2),repeat=len(optional)):
            S=np.zeros(len(X),dtype=np.int16)
            S[jx]=1
            for u,bit in zip(optional,bits):
                for x in u: S[X.index(x)]=bit
            s=int(S.sum())
            assert sum(c2(int(t)) for t in S@see)==c2(s)
            d=h+1-s
            r=cc+delta-S@see
            q=c2(d-1)-tab[r+22].sum(axis=1)
            use=np.flatnonzero((q<0)&(lb<=1+S).all(axis=1))
            if not len(use): continue
            overload=r[:,pairs].sum(axis=1)>d
            counts["negative least completions"]+=len(use)
            counts["of those overloaded"]+=int(overload[use].sum())
            z=np.zeros((len(use),len(F)),dtype=np.int16)
            z[:,ix[E]],z[:,ix[T]]=a,h
            z[:,inds(I)],z[:,inds(P)],z[:,inds(X)]=cc[use],bb[use],np.maximum(lb[use],2*S)
            good=np.flatnonzero((z@cuts.T>=0).all(axis=1))
            counts["pass integer cuts"]+=len(good)
            for t in sorted(good,key=lambda t:not overload[use[t]]):
                v=z[t]
                err=bad_interval(v)
                if err:
                    failed[err[:2]]+=1
                    if "failed" not in examples: examples["failed"]=(err,d,tuple(map(int,r[use[t]])),int(q[use[t]]))
                    continue
                V,Q=direct(v)
                assert Q==q[use[t]] and V>=0
                counts["nef"]+=1
                counts["nef overloaded"]+=int(overload[use[t]])
                hist[(V,Q)]+=1
                k="positive" if V else "zero"
                if k not in examples:
                    examples[k]=(V,Q,d,tuple(map(int,r[use[t]])),[(key(f),int(v[ix[f]])) for f in F if v[ix[f]]])
    print("h",h,"counts",dict(counts),"volume,Q hist",sorted(hist.items())[:60],
          "failed intervals",failed.most_common(4),"examples",examples,flush=True)
print("exact LP optima",optimum.cache_info())
```
