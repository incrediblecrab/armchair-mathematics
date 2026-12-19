```python
from itertools import combinations, product
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from math import lcm
import numpy as np
from scipy.optimize import linprog

E,T=frozenset(range(2,12)),frozenset(range(2,8))
K,J=frozenset((8,9)),frozenset((2,8,10))
def span(s):
    v={0}
    for x in s: v|={y^x for y in v}
    return frozenset(v)
def key(s): return tuple(sorted(s))
def tau(s): return frozenset(x^int(bool(x&4)) for x in s)
def orb(fs): return [tuple(sorted({f,tau(f)},key=key)) for f in fs if key(f)<=key(tau(f))]
byrank=[sorted({span(s)&E for s in combinations(E,k) if len(span(s))==2**k},key=key) for k in range(5)]
F=sum(byrank,[]); ix={f:i for i,f in enumerate(F)}
L,H=byrank[2:4]; I=[l for l in L if l<=T]; X=[l for l in L if not l<=T]; P=[p for p in H if p!=T]
def idx(fs): return [ix[f] for f in fs]
O=orb(I); imap=[next(n for n,u in enumerate(O) if i in u) for i in I]
parent=[I.index(p&T) for p in P]
above=np.array([[j for j,p in enumerate(P) if x<p] for x in X])
see=np.array([[int(any(parent[j]==n for j in js)) for n in range(len(I))] for js in above])
pairs=[j for j,i in enumerate(I) if len(i)==2]
assert np.min(see[:,pairs].sum(1))==1
def c2(x): return x*(x-1)//2
def c3(x): return x*(x-1)*(x-2)//6
tab=np.array([c2(x) for x in range(-22,30)],dtype=np.int16)
choices=[]
for u in O:
    p0=[p for p in P if p&T==u[0]]
    opts=[]
    for vals in product(range(3),repeat=len(p0)):
        e=dict(zip(p0,vals))
        if len(u)>1: e.update({tau(p):v for p,v in zip(p0,vals)})
        if sum(vals)<=2 and all(v>=max(int(K<p),2*int(J<p)) for p,v in e.items()): opts.append(e)
    choices.append(opts)
es=[np.array([next(g[p] for g in gs if p in g) for p in P],dtype=np.int16) for gs in product(*choices)]

eye=np.eye(len(F),dtype=np.int16); cuts={}; intervals=[]
for ra in range(3):
    for rb in range(ra+2,5):
        for A,B in product(byrank[ra],byrank[rb]):
            if not A<B: continue
            U=[f for f in byrank[ra+1] if A<f<B]
            G=[f for f in F if A<f<B and f not in U]
            M=np.array([[int(u<g) for u in U] for g in G],dtype=np.int16).reshape(len(G),len(U))
            low=eye[idx(U)]-eye[ix[A]]
            base=eye[ix[B]]-eye[ix[A]]-low.sum(0)
            ds=eye[idx(G)]-eye[ix[A]]-M@low
            ts=[()]+[(j,) for j in range(len(G))]+[(i,j) for i,j in combinations(range(len(G)),2) if not (M[i]&M[j]).any()]
            for t in ts:
                v=base.copy()
                for j in t: v-=ds[j]
                v[:11]=0
                if v.any(): cuts.setdefault(tuple(v),(key(A),key(B),tuple(key(G[j]) for j in t)))
            if G: intervals.append((ix[A],ix[B],idx(U),idx(G),M))
CV=np.array(list(cuts),dtype=np.int16); desc=list(cuts.values())
intervals.sort(key=lambda t:(len(t[3]),len(t[2])))
def scaled(v):
    f=[Fraction(float(x)).limit_denominator(10000) for x in v]
    t=lcm(*(x.denominator for x in f))
    return t,np.array([int(x*t) for x in f],dtype=np.int64)
@lru_cache(None)
def opt(n,r):
    M=intervals[n][4].astype(np.int64); r=np.array(r,dtype=np.int64)
    lp=linprog(np.ones(M.shape[1]),A_ub=-M,b_ub=-r,bounds=(0,None),method='highs')
    assert lp.success
    t,w=scaled(lp.x); s,y=scaled(-lp.ineqlin.marginals)
    assert (w>=0).all() and (M@w>=t*r).all() and (y>=0).all() and (y@M<=s).all()
    assert int(w.sum())*s==int(y@r)*t
    return Fraction(int(w.sum()),t)
def nef(z):
    for n,(A,B,U,G,M) in enumerate(intervals):
        v=z[U]-z[A]; budget=int(z[B]-z[A]-v.sum()); raw=z[G]-z[A]-M@v
        if raw.clip(min=0).sum()>budget and opt(n,tuple(map(int,raw)))>budget: return False
    return True
def direct(z):
    a=int(z[ix[E]]); b={p:int(z[ix[p]]) for p in H}
    V=a**3-sum(t**3 for t in b.values()); Q=c3(a-1)-sum(c3(t) for t in b.values())
    chi=-c3(a-1)+sum(sum((j-1)*(j-2)//2 for j in range(1,t+1)) for t in b.values())
    for l in L:
        bs=[v for p,v in b.items() if l<p]; B,k,c=sum(bs),len(bs),int(z[ix[l]])
        V-=3*(a-B)*c*c+2*(k-1)*c**3
        Q+=(1-a+B)*c2(c)-2*(k-1)*c3(c+1)
        chi+=sum((1-j)*(1-a+B+j*(1-k)) for j in range(1,c+1))
    assert Q==-chi
    return V,Q

negative=[]; kx,jx=X.index(K),X.index(J)
for h in (4,5,6):
    a=h+2
    C=np.array(list(product(range(h+1),repeat=len(O))),dtype=np.int16)[:,imap]
    keep=C[:,pairs].sum(1)<=h
    for p in T: keep &= C[:,[j for j,i in enumerate(I) if p in i]].sum(1)<=h
    C=C[keep]; counts=Counter(); scores=Counter(); good=[]
    for e in es:
        cap=e[above].min(1); b=C[:,parent]+e
        lb=np.maximum(0,(b[:,above].sum(2)-a+1)//2)
        ok=(b.max(1)<=h)&(lb<=cap).all(1)&(lb[:,kx]<=1)
        cc,bb,lo=C[ok],b[ok],lb[ok]
        if not len(cc): continue
        lo[:,kx]=1
        de=np.array([int(any(parent[j]==n and e[j]==2 for j in range(len(P)))) for n in range(len(I))])
        assert sum(de[pairs])==sum(e[above[kx]])-3
        optional=[u for u in orb(X) if J not in u and K not in u and cap[X.index(u[0])]==2]
        for bits in product(range(2),repeat=len(optional)):
            S=np.zeros(len(X),dtype=np.int16); S[jx]=1
            for u,bit in zip(optional,bits):
                for x in u: S[X.index(x)]=bit
            assert sum(map(c2,S@see))==c2(int(S.sum()))
            d=h+1-int(S.sum()); r=cc+de-S@see
            q=c2(d-1)-tab[r+22].sum(1)
            use=np.flatnonzero((lo<=1+S).all(1))
            assert not (r[use][:,pairs].sum(1)>d).any()
            counts['all least']+=len(use)
            z=np.zeros((len(use),len(F)),dtype=np.int16)
            z[:,ix[E]],z[:,ix[T]]=a,h
            z[:,idx(I)],z[:,idx(P)],z[:,idx(X)]=cc[use],bb[use],np.maximum(lo[use],2*S)
            for st in range(0,len(use),512):
                zz=z[st:st+512]; qq=q[use[st:st+512]]
                bad=(zz@CV.T<0)
                if (qq<0).any(): negative.append(bad[qq<0])
                valid=~bad.any(1)
                scores.update(map(int,qq[valid]))
                for row,s in zip(zz[valid&(qq<=h)],qq[valid&(qq<=h)]):
                    v,q2=direct(row); assert q2==s
                    good.append((int(s),-v,row.copy()))
    good.sort(key=lambda t:t[:2])
    first=None; rejected=0; zeroVol=0
    for s,nv,row in good:
        if not nef(row): rejected+=1; continue
        assert nv<=0
        if nv==0: zeroVol+=1; continue
        first=(s,-nv,[(key(f),int(row[ix[f]])) for f in I+X+P if row[ix[f]]])
        break
    print("h",h,"least",counts['all least'],"smallest integer-cut scores and multiplicities",sorted(scores.items())[:5],
          "first big nef (Q,V,positive heights other than T,E)",first,
          "preceding LP rejects,nef zero-volume",rejected,zeroVol,flush=True)
B=np.vstack(negative); left=np.ones(len(B),dtype=bool)
print("pooled negative rows",len(B))
while left.any():
    n=B[left].sum(0)
    j=max(range(len(CV)),key=lambda j:(n[j],-np.count_nonzero(CV[j]),-int(abs(CV[j]).sum())))
    assert n[j]>0
    print("cut",desc[j],"eliminates",int(n[j]),flush=True)
    left &= ~B[:,j]
```
