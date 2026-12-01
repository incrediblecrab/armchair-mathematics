```python
from collections import Counter, defaultdict
from functools import cache, lru_cache
from itertools import combinations_with_replacement, permutations
from math import comb, sqrt
from fractions import Fraction
from time import monotonic
import numpy as np

start = monotonic()

@cache
def canon(B):
    if not B:
        return ()
    def rep(C):
        cols = sorted(sum(((u >> i) & 1) << j for j,u in enumerate(C))
                      for i in range(max(C).bit_length()))
        cols = [c for c in cols if c]
        return tuple(sum(1 << i for i,c in enumerate(cols) if c & (1 << j))
                     for j in range(len(C)))
    return min(map(rep, permutations(B)))

old, extra = set(), set()
for d in range(3,8):
    for m in (2,3):
        part = set()
        for cols in combinations_with_replacement(range(1,1 << m),d):
            B = tuple(sum(1 << i for i,c in enumerate(cols) if c & (1 << j))
                      for j in range(m))
            if min(u.bit_count() for u in B) >= 3:
                part.add(canon(B))
        for B in part:
            (old if d >= 5 and len(set(B)) == m else extra).add(B)
        print("union dimension, number of supports, distinct-support orbits, all orbits:",
              d,m,sum(len(set(B))==m for B in part),len(part))
assert len(old)==256

def effective(B):
    # Three generic vectors spanning the same rational 3-space kill the
    # whole space. The simplification is PG(n-4,q), with n replaced by n-3
    # in the no-support recurrence, so the excess e=n-r-3 is unchanged.
    return () if len(B)==3 and len(set(B))==1 and B[0].bit_count()==3 else B

sep = {
 7: [(114,-128),(461,-196)],
 8: [(98,-124),(237,-150)],
 9: [(89,-122),(167,-136),(737,-254)],
 10: [(83,-120),(135,-130),(352,-174)],
 11: [(79,-118),(116,-124),(235,-150),(1083,-338)],
 12: [(77,-118),(105,-124),(181,-138),(495,-210)],
 13: [(74,-116),(97,-122),(151,-132),(318,-170),(1497,-446)],
 14: [(73,-116),(91,-120),(131,-128),(237,-152),(663,-254)],
 15: [(72,-118),(87,-120),(118,-124),(191,-142),(414,-196),(1981,-578)]
}
@cache
def geom(h):
    return tuple((-1)**i * comb(h-i,i) for i in range(h//2+1))

def engine(q, bits=0):
    def shift(x,k):
        return x << (bits*k) if bits else x*q**k

    @cache
    def gb(n,k):
        if not 0 <= k <= n: return 0
        if k==0 or k==n: return 1
        return gb(n-1,k-1)+shift(gb(n-1,k),k)

    @cache
    def data(B):
        m=len(B); full=(1<<m)-1
        U=[0]*(full+1)
        for S in range(1,full+1):
            U[S]=U[S&(S-1)] | B[(S&-S).bit_length()-1]
        dim=[u.bit_count() for u in U]

        @cache
        def hist(w,T,K):
            if not K:
                out={}
                for a in range(w+1):
                    v={}
                    for S in range(T+1):
                        if S&T!=S: continue
                        n,k=w-dim[S],a-dim[S]
                        v[S]=(gb(n,k),comb(n,k) if 0<=k<=n else 0)
                    for j in range(m):
                        i=1<<j
                        if T&i:
                            for S in v:
                                if not S&i:
                                    x,b=v[S]; y,c=v[S|i]
                                    v[S]=x-y,b+c
                    out.update({(a,S):p for S,p in v.items()})
            else:
                i=K&-K; L=K^i
                out=hist(w,T,L).copy()
                for (u,T1),(x,b) in hist(w,T,L).items():
                    if not i&T1: continue
                    L1=L&T1
                    for (a,S),(y,c) in hist(u,T1,L1).items():
                        if not S&i and a-(S&L1).bit_count()==u-L1.bit_count()-1:
                            z,e=out[a,S]; out[a,S]=z-x*y,e+b*c
            assert all(x>=0 and (not bits or b.bit_length()<bits) for x,b in out.values())
            return {k:p for k,p in out.items() if p[0]}

        d=dim[-1]; cnt=Counter(); bd=Counter()
        for (a,S),(x,b) in hist(d,full,full).items():
            C=canon(tuple(u for j,u in enumerate(B) if S&(1<<j)))
            cnt[a,C]+=x; bd[a,C]+=b
        hist.cache_clear()
        assert cnt[0,()]==1 and cnt[d,B]==1
        return d,tuple((a,C,x,bd[a,C]) for (a,C),x in cnt.items())

    @cache
    def F(B,w):
        if not w: return (1,),1
        d,H=data(B); s=w-len(B)
        p=[0]*(1+s//2); bound=0
        for a,C,x,b in H:
            for j in range(min(w-d,w-1-a)+1):
                h=s-a-j+len(C)
                assert h>0
                v,e=V(C,a+j,h)
                f=(-1)**(h+1)*x*gb(w-d,j)
                for k,z in enumerate(v): p[k]+=shift(f*z,j*(d-a))
                bound+=b*comb(w-d,j)*e
        return tuple(p),bound

    @lru_cache(maxsize=600)
    def V(C,u,h):
        p,b=F(C,u); g=geom(h)
        v=[0]*(len(p)+len(g)-1)
        for j,c in enumerate(g):
            for k,z in enumerate(p): v[j+k]+=z*c
        return tuple(v),b*sum(map(abs,g))

    def rows(B,r):
        B=effective(B)
        d,H=data(B); base=r+len(B)-d; D=(r-1)//2
        A=[[0]*(D+1) for _ in range(r)]; bounds=[0]*r
        for a,C,x,b in H:
            for j in range(r-a+len(C)):
                h=r-a-j+len(C)
                v,e=V(C,a+j,h-1)
                f=(-1)**(h+1)*x
                for k,z in enumerate(v): A[j][k]+=shift(f*z,j*(d-a))
                bounds[j]+=b*e
        for l in range(r):
            p=[0]*(D+1); bound=0
            for j in range(l,min(r,l+base+1)):
                f=gb(base,j-l)
                for k,z in enumerate(A[j]): p[k]+=shift(f*z,l*(base-j+l))
                bound+=bounds[j]*comb(base,j-l)
            yield p,bound
    return rows

bits=384
base=1<<bits
def decode(x,b):
    assert b.bit_length()<bits
    out=[]
    while x:
        a=x&(base-1)
        if a>=base//2: a-=base
        out.append(a); x=(x-a)>>bits
    assert sum(map(abs,out))<=b
    return out

def prefix(c,q):
    y=0
    for v in reversed(c):
        y=q*y+v
        if y<0: return False
    return y>0

def val(c,q):
    y=0
    for v in reversed(c): y=q*y+v
    return y

def prime_power(q):
    p=next(i for i in range(2,q+1) if q%i==0)
    while q%p==0: q//=p
    return q==1

rows=engine(base,bits)
patch=defaultdict(set,{14:{4,5},15:{4,5,7,8}})
unresolved=[]
for r,zs in sep.items():
    D=(r-1)//2
    count=0; threshold=2
    for B in sorted(extra):
        for l,(p,bound) in enumerate(rows(B,r)):
            tests=[(p[0],bound),(p[-1],bound)]
            for j,(u,v) in enumerate(zs,1):
                y=p[-1]; f=256
                for c in p[-2::-1]:
                    y=c*f-((u*y)<<bits)-v*y
                    f*=256
                tests.append(((-1)**j*y,bound*max(256,abs(u)+abs(v))**D))
            for j,(x,b) in enumerate(tests):
                count+=1
                c=decode(x,b)
                if not c or c[-1]<=0:
                    unresolved.append((r,B,l,j))
                    continue
                hi=2
                while not prefix(c,hi): hi*=2
                threshold=max(threshold,hi)
                for q in range(2,hi):
                    if prime_power(q) and val(c,q)<=0: patch[r].add(q)
    print("extra orbits symbolic",r,len(extra),"sign tests",count,
          "real-q Horner threshold",threshold,"finite prime powers to patch",
          sorted(patch[r]),"elapsed",round(monotonic()-start,1),flush=True)

def neg(p,z):
    a,b=z.numerator,z.denominator
    y=p[-1]; f=b
    for c in p[-2::-1]: y=c*f-a*y; f*=b
    return y

for q in sorted(set.union(*patch.values())):
    rows=engine(q)
    for r in sep:
        if q not in patch[r]: continue
        P=[p for B in sorted(old|extra) for p,_ in rows(B,r)]
        roots=[]
        for p in P:
            f=np.roots([c/max(p) for c in p[::-1]])
            assert max(abs(f.imag))<1e-7
            roots.append(np.sort(-f.real))
        roots=np.array(roots)
        lo,hi=roots.max(axis=0)[:-1],roots.min(axis=0)[1:]
        assert np.all((0<lo)&(lo<hi))
        zs=[]
        for a,b in zip(lo,hi):
            for den in range(1,10001):
                z=Fraction(round(den*sqrt(a*b)),den)
                if a<float(z)<b: break
            zs.append(z)
        assert all(p[0]>0 and p[-1]>0 and
                   all((-1)**j*neg(p,z)>0 for j,z in enumerate(zs,1)) for p in P)
        print("PATCH certified rank",r,"q",q,"rows",len(P),
              "exact |t| separators",list(map(str,zs)),flush=True)
print("symbolic unresolved",len(unresolved),unresolved[:5],
      "total orbits",len(old|extra),"elapsed",round(monotonic()-start,1))
```
