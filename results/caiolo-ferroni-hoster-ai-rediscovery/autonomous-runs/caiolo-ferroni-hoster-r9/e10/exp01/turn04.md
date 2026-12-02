```python
from collections import Counter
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

cases = set()
for d in (5,6,7):
    for m in (2,3):
        for cols in combinations_with_replacement(range(1,1<<m),d):
            B=tuple(sum(1<<i for i,c in enumerate(cols) if c & (1<<j)) for j in range(m))
            if min(u.bit_count() for u in B)>=3 and len(set(B))==m:
                cases.add(canon(B))
cases=sorted(cases)
assert len(cases)==256

@cache
def geom(h):
    return tuple((-1)**i * comb(h-i,i) for i in range(1+h//2))

@cache
def gn(h):
    return sum(map(abs,geom(h)))

# Evaluate integer polynomials in the field-size variable at q=2^bits.
# Accompany each vector with an upper bound on the SUM of the l1 norms
# of its coefficient polynomials, so balanced Kronecker decoding is exact.
def engine(bits, packed=False):
    @cache
    def gb(n,k):
        if not 0<=k<=n: return 0
        if k==0 or k==n: return 1
        return gb(n-1,k-1)+(gb(n-1,k) << (bits*k))

    @cache
    def data(B):
        m=len(B)
        full=(1<<m)-1
        U=[0]*(full+1)
        for S in range(1,full+1):
            U[S]=U[S&(S-1)] | B[(S&-S).bit_length()-1]
        dim=[x.bit_count() for x in U]
        @cache
        def hist(w,T,K):
            if not K:
                out={}
                for a in range(w+1):
                    v={}
                    for S in range(T+1):
                        if S&T!=S: continue
                        n,k=w-dim[S],a-dim[S]
                        v[S]=(gb(n,k), comb(n,k) if 0<=k<=n else 0)
                    for i in range(m):
                        b=1<<i
                        if T&b:
                            for S in v:
                                if not S&b:
                                    x,h=v[S]; y,g=v[S|b]
                                    v[S]=x-y,h+g
                    out.update({(a,S):p for S,p in v.items()})
            else:
                i=K&-K; L=K^i
                old=hist(w,T,L)
                out=old.copy()
                for (v,T1),(c,ch) in old.items():
                    if not i&T1: continue
                    L1=L&T1
                    for (a,S),(g,gh) in hist(v,T1,L1).items():
                        if not S&i and a-(S&L1).bit_count()==v-L1.bit_count()-1:
                            x,h=out[a,S]
                            out[a,S]=x-c*g,h+ch*gh
            assert all(x>=0 for x,h in out.values())
            if packed: assert all(h.bit_length()<bits for x,h in out.values())
            return {k:p for k,p in out.items() if p[0]}
        d=dim[-1]
        cnt=Counter(); bound=Counter()
        for (a,S),(v,h) in hist(d,full,full).items():
            C=canon(tuple(u for j,u in enumerate(B) if S&(1<<j)))
            cnt[a,C]+=v
            bound[a,C]+=h
        hist.cache_clear()
        return d,tuple((a,C,c,bound[a,C]) for (a,C),c in cnt.items())

    @cache
    def F(B,w):
        if not w: return (1,),1
        d,hist=data(B); s=w-len(B)
        out=[0]*(1+s//2); bound=0
        for a,C,c,ch in hist:
            for j in range(min(w-d,w-1-a)+1):
                h=s-a-j+len(C)
                v,vh=V(C,a+j,h)
                f=(-1)**(h+1)*c*gb(w-d,j)
                sh=bits*j*(d-a)
                for k,x in enumerate(v): out[k]+=(f*x)<<sh
                bound+=ch*comb(w-d,j)*vh
        return tuple(out),bound

    @lru_cache(maxsize=800 if packed else 6000)
    def V(C,u,h):
        assert h>=0
        p,b=F(C,u)
        out=[0]*(len(p)+h//2)
        for j,g in enumerate(geom(h)):
            for k,x in enumerate(p): out[j+k]+=g*x
        return tuple(out),b*gn(h)

    def rows(B,r):
        d,hist=data(B); base=r+len(B)-d; D=(r-1)//2
        byj=[[0]*(D+1) for _ in range(r)]; bounds=[0]*r
        for a,C,c,ch in hist:
            for j in range(r-a+len(C)):
                h=r-a-j+len(C)
                v,b=V(C,a+j,h-1)
                f=(-1)**(h+1)*c; sh=bits*j*(d-a)
                for k,x in enumerate(v): byj[j][k]+=(f*x)<<sh
                bounds[j]+=b*ch
        for l in range(r):
            p=[0]*(D+1); bound=0
            for j in range(l,min(r,l+base+1)):
                f=gb(base,j-l); sh=bits*l*(base-j+l)
                for k,x in enumerate(byj[j]): p[k]+=(f*x)<<sh
                bound+=bounds[j]*comb(base,j-l)
            yield p,bound
    return rows

def simple(a,b):
    # Choose away from either edge of a numerically proposed gap.
    mid=sqrt(a*b)
    for den in (8,16,32,64,128,256,1024,4096,65536):
        f=Fraction(mid).limit_denominator(den)
        if a+(mid-a)/3 < float(f) < b-(b-mid)/3:
            return f
    return Fraction(mid)

ranks=range(7,16)
gaps={}
for bits in (1,2,3,4,6,10,20):
    rows=engine(bits)
    for r in ranks:
        roots=[]
        for B in cases:
            for p,_ in rows(B,r):
                y=[v<<(bits*i) for i,v in enumerate(p)]
                f=np.roots([c/max(y) for c in y[::-1]])
                assert max(abs(f.imag))<1e-6
                roots.append(np.sort(-f.real))
        roots=np.array(roots)
        gaps[bits,r]=(roots.max(axis=0)[:-1], roots.min(axis=0)[1:])

seps={}
for r in ranks:
    for first in (1,2,3,4,6,10,20):
        sel=[(a,b) for (k,s),(a,b) in gaps.items() if s==r and k>=first]
        lo=np.maximum.reduce([a for a,b in sel]); hi=np.minimum.reduce([b for a,b in sel])
        if np.all((0<lo)&(lo<hi)):
            seps[r]=[simple(a,b) for a,b in zip(lo,hi)]
            break
    assert r in seps
print("separator proposals ready in",round(monotonic()-start,1),"seconds",flush=True)

bits=256
base=1<<bits
rows=engine(bits,packed=True)

def unpack(x,bound):
    assert bound.bit_length()<bits
    if not x: return []
    sign=1 if x>0 else -1
    x=abs(x)
    data=x.to_bytes(((x.bit_length()+bits-1)//bits)*(bits//8),"little")
    out=[]; carry=0
    for j in range(0,len(data),bits//8):
        v=int.from_bytes(data[j:j+bits//8],"little")+carry
        carry=int(v>=base//2)
        out.append(sign*(v-carry*base))
    if carry: out.append(sign)
    while out and not out[-1]: out.pop()
    assert sum(map(abs,out))<=bound
    return out

def horner_ok(c,q):
    # Every descending prefix nonnegative at q implies positivity for every Q>=q.
    v=0
    for b in reversed(c):
        v=v*q+b
        if v<0: return False
    return v>0

def eval_scaled(p,z):
    a,b=z.numerator,z.denominator
    x,power=p[-1],b
    for c in p[-2::-1]:
        x=c*power-((a*x)<<bits)
        power*=b
    return x

for r in ranks:
    D=(r-1)//2; sep=seps[r]
    threshold=2; bad=[]; degree=0; height=0
    for B in cases:
        for l,(p,bound) in enumerate(rows(B,r)):
            tests=[(p[0],bound),(p[-1],bound)]
            tests.extend(((-1)**j*eval_scaled(p,z),bound*max(z.numerator,z.denominator)**D)
                         for j,z in enumerate(sep,1))
            for j,(x,b) in enumerate(tests):
                c=unpack(x,b); degree=max(degree,len(c)-1); height=max(height,b.bit_length())
                if not c or c[-1]<0:
                    bad.append((B,l,j)); continue
                if not horner_ok(c,threshold):
                    hi=2*threshold
                    while not horner_ok(c,hi): hi*=2
                    lo=threshold
                    while hi>lo+1:
                        mid=(hi+lo)//2
                        if horner_ok(c,mid): hi=mid
                        else: lo=mid
                    threshold=hi
    print("rank",r,"all q >=",threshold,"except unresolved rows",len(bad),
          "first unresolved",bad[:2],"scaled separators",list(map(str,sep)),
          "max degree and norm-bound bits",degree,height,
          "elapsed",round(monotonic()-start,1),flush=True)
    if monotonic()-start>215: break
```
