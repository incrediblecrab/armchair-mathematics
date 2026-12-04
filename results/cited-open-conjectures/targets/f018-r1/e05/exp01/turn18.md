```python
from collections import Counter
from functools import lru_cache
from itertools import combinations
from math import comb
from fractions import Fraction
import numpy as np
import sympy as sp

# Exhaust all powers at total degrees 9 and 10 in this seed, on every
# compatible support realizing all three turns. Quotient only by rotation.
seed=((0,3),(3,6),(0,6),(0,2),(3,5),(6,8))
def edge(i,j): return tuple(sorted((i%9,j%9)))
def cross(e,f):
    a,b=e;c,d=f
    return a<c<b<d or c<a<d<b
wing=[edge(3*i+1,3*i+3) for i in range(3)]
walk={edge(3*i+2-l,3*i+5-r):(i,l,r)
      for i in range(3) for l in (0,1) for r in (0,1)}
D=sorted(set(walk)|set(wing))
sup=[s for n in range(3,7) for s in combinations(D,n)
     if not any(cross(e,f) for e,f in combinations(s,2)) and
     {walk[e][0] for e in s if e in walk}=={0,1,2}]
rot=[[D.index(edge(a+3*k,b+3*k)) for a,b in D] for k in range(3)]
rad=32; U=[rad**i for i in range(6)]
S=sp.symbols('a0 a1 a2 x0 x1 x2')
@lru_cache(None)
def pto(e):
    i,j=e
    if j-i in (1,8):return sp.Integer(1)
    if e in seed:return S[seed.index(e)]
    k,l=next(f for f in seed if cross(e,f))
    def P(a,b):return pto(edge(a,b))
    return sp.cancel((P(i,k)*P(j,l)+P(i,l)*P(j,k))/P(k,l))

@lru_cache(None)
def pterms(e):
    n,d=sp.fraction(pto(e))
    assert d==sp.prod(v for v,f in zip(S,seed) if cross(e,f))
    return {sum(a*b for a,b in zip(u,U)):int(c) for u,c in sp.Poly(n,*S).terms()}
def walkterms(e):
    if e in wing:return [0,U[wing.index(e)]]
    i,l,r=walk[e];j=(i+1)%3;k=(i+2)%3
    return ([U[i]+a*U[i]+b*U[j] for a in range(l+1) for b in range(r+1)]
            +[U[k]+U[3+j]+a*U[i] for a in range(l+1)]+[U[j]+U[3+i]+U[3+j]])
terms=[walkterms(e) for e in D]
assert all(Counter(f)==pterms(e) for e,f in zip(D,terms))
assert 64*7**20<2**63 and 2*10+2<rad

def compositions(n,k):
    for cuts in combinations(range(1,n),k-1):
        ps=(0,)+cuts+(n,)
        yield tuple(b-a for a,b in zip(ps,ps[1:]))
trie={}
for s in sup:
    ids=[D.index(e) for e in s]
    for deg in (9,10):
        for p in compositions(deg,len(s)):
            word=tuple(i for i,m in zip(ids,p) for _ in range(m))
            orb={tuple(sorted(perm[i] for i in word)) for perm in rot}
            if word!=min(orb):continue
            t=trie
            for i in word:t=t.setdefault(i,{})
            t[-1]=(s,p,len(orb))

def mul(keys,cs,offsets):
    raw=np.concatenate([keys+x for x in offsets])
    ix=raw.argsort(kind='stable')
    sk=raw[ix]
    starts=np.r_[0,np.flatnonzero(sk[:-1]!=sk[1:])+1]
    return sk[starts],np.add.reduceat(np.tile(cs,len(offsets))[ix],starts)

@lru_cache(None)
def labels(s):
    K=[]
    for i in range(3):
        L={l for e in s if e in walk for g,l,r in [walk[e]] if g==i}
        R={r for e in s if e in walk for g,l,r in [walk[e]] if (g+1)%3==i}
        K.append('F' if L==R=={1} else 'N' if L==R=={0} else 'R' if L=={0} else 'L')
    return tuple(('central: fixed partial-left' if K[j] in 'RL' and
                  any(K[i]=='L' for i in range(3) if i!=j) else 'central: other') for j in range(3))+tuple(
                  'outer: unpinned partial-left' if 'L' in K and
                  not any(K[i]=='N' for i in range(3) if i!=j) else 'outer: other' for j in range(3))

@lru_cache(None)
def independent(word,target):
    if not word:return int(target==(0,)*6)
    ans=0
    for v,b in pterms(D[word[-1]]).items():
        rem=tuple(a-v//w%rad for a,w in zip(target,U))
        if min(rem)>=0:ans+=b*independent(word[:-1],rem)
    return ans

counts=Counter();best={}
def check(keys,cs,s,p,orb):
    n=sum(p);counts[n,'products represented']+=orb;counts[n,'products expanded']+=1
    end=np.append(keys,2**40)
    for j,(step,label) in enumerate(zip(U,labels(s))):
        target=keys+2*step
        ix=end.searchsorted(target)
        ii=np.flatnonzero(end[ix]==target)
        if not ii.size:continue
        L=cs[ii];R=cs[ix[ii]];mid=keys[ii]+step;im=end.searchsorted(mid)
        M=np.where(end[im]==mid,cs[im],0)
        num=M*M;den=L*R
        counts[n,label,'triples expanded']+=len(ii)
        counts[n,label,'triples represented']+=orb*len(ii)
        counts[n,label,'equalities represented']+=orb*int(np.count_nonzero(num==den))
        bins=64*num//den;low=int(bins.min()); key=(n,label)
        if key in best and low>best[key][0]:continue
        shift=tuple(sum(m for e,m in zip(s,p) if cross(e,f)) for f in seed)
        for t in np.flatnonzero(bins==low):
            a,b=int(num[t]),int(den[t])
            if key in best and a*best[key][2]>=b*best[key][1]:continue
            u=int(mid[t])
            center=tuple(u//w%rad-d for w,d in zip(U,shift))
            triple=tuple(int(c[t]) for c in (L,M,R))
            best[key]=(low,a,b,s,p,seed[j],center,triple)
            if a<b:
                word=tuple(D.index(e) for e,m in zip(s,p) for _ in range(m))
                for delta,expected in zip((-1,0,1),triple):
                    target=tuple((u+delta*step)//w%rad for w in U)
                    assert independent(word,target)==expected
                print("PTOLEMY VIOLATION:",seed,*best[key][3:],flush=True)
                raise SystemExit
def visit(t,keys,cs):
    if -1 in t:check(keys,cs,*t[-1])
    for i,child in t.items():
        if i!=-1:visit(child,*mul(keys,cs,terms[i]))
visit(trie,np.array([0],dtype=np.int64),np.array([1],dtype=np.int64))
for n in (9,10):
    assert counts[n,'products represented']==sum(comb(n-1,len(s)-1) for s in sup)
    print("degree",n,": actual expansions",counts[n,'products expanded'],
          "monomials including rotations",counts[n,'products represented'])
    for (deg,label),(low,a,b,*case) in sorted(best.items()):
        if deg==n:
            print(label,"triples expanded / including rotations / equalities",
                  *(counts[n,label,z] for z in ('triples expanded','triples represented','equalities represented')),
                  "exact minimum M^2/LR",Fraction(a,b),"support,powers,direction,center,triple",case)
```


