```python
from collections import Counter, defaultdict
from functools import cache, lru_cache
from itertools import combinations_with_replacement, permutations
from math import comb
from fractions import Fraction
from time import monotonic
import numpy as np

@cache
def canonical(B):
    if not B:
        return ()
    def rep(C):
        cols = sorted(sum(((u >> i) & 1) << j for j,u in enumerate(C))
                      for i in range(max(C).bit_length()))
        cols = [c for c in cols if c]
        return tuple(sum(1 << i for i,c in enumerate(cols) if c & (1 << j))
                     for j in range(len(C)))
    return min(map(rep, permutations(B)))

def arrangements(d,m):
    out = set()
    for cols in combinations_with_replacement(range(1,1<<m),d):
        B = tuple(sum(1<<i for i,c in enumerate(cols) if c & (1<<j)) for j in range(m))
        if min(u.bit_count() for u in B)>=3 and len(set(B))==m:
            out.add(canonical(B))
    return sorted(out)

cases = [B for d in (5,6,7) for m in (2,3) for B in arrangements(d,m)]
assert len(cases)==256

@cache
def geom(h):
    return tuple((-1)**i * comb(h-i,i) for i in range(1+h//2))

@lru_cache(maxsize=24000)
def mul(p,h):
    v=[0]*(len(p)+h//2)
    for j,b in enumerate(geom(h)):
        for i,c in enumerate(p):
            v[i+j]+=b*c
    return tuple(v)

def add(v,p,c):
    for i,b in enumerate(p):
        v[i]+=c*b

def engine(q):
    @cache
    def gb(n,k):
        if not 0<=k<=n: return 0
        if k==0 or k==n: return 1
        return gb(n-1,k-1)+q**k*gb(n-1,k)

    @cache
    def data(B):
        full=(1<<len(B))-1
        U=[0]*(full+1)
        for S in range(1,full+1):
            U[S]=U[S&(S-1)]|B[(S&-S).bit_length()-1]
        dim=[u.bit_count() for u in U]

        # Count old flats inside a w-space, tracking precisely which marked
        # supports T it contains. K indexes projections already performed.
        @cache
        def hist(w,T,K):
            if not K:
                out={}
                for a in range(w+1):
                    v={S:gb(w-dim[S],a-dim[S]) for S in range(T+1) if S&T==S}
                    for i in range(len(B)):
                        b=1<<i
                        if T&b:
                            for S in v:
                                if not S&b: v[S]-=v[S|b]
                    out.update({(a,S):c for S,c in v.items() if c})
                return out
            i=K&-K
            L=K^i
            old=hist(w,T,L)
            out=old.copy()
            for (v,T1),c in old.items():
                if not T1&i: continue
                L1=L&T1
                rankF=v-L1.bit_count()
                # W disappears iff its old join with B_i covers it.
                # This old join F is unique, so there is no double counting.
                for (a,S),g in hist(v,T1,L1).items():
                    if not S&i and a-(S&L1).bit_count()==rankF-1:
                        out[a,S]-=c*g
            assert min(out.values())>=0
            return {k:c for k,c in out.items() if c}

        d=dim[-1]
        counts=Counter()
        for (a,S),c in hist(d,full,full).items():
            C=canonical(tuple(u for j,u in enumerate(B) if S&(1<<j)))
            counts[a,C]+=c
        hist.cache_clear()
        assert counts[0,()]==1 and counts[d,B]==1
        return d,tuple((a,C,c) for (a,C),c in counts.items())

    @cache
    def F(B,w):
        if w==0: return (1,)
        d,hist=data(B)
        s=w-len(B)
        v=[0]*(1+s//2)
        for a,C,c in hist:
            for j in range(min(w-d,w-a-1)+1):
                h=s-a-j+len(C)
                assert h>0
                add(v,mul(F(C,a+j),h),(-1)**(h+1)*c*gb(w-d,j)*q**(j*(d-a)))
        return tuple(v)

    def rows(B,r):
        d,hist=data(B)
        base=r+len(B)-d
        P=[[0]*(1+(r-1)//2) for _ in range(r)]
        for a,C,c in hist:
            for j in range(r-a+len(C)):
                h=r-a-j+len(C)
                v=mul(F(C,a+j),h-1)
                g=(-1)**(h+1)*c*q**(j*(d-a))
                for l in range(max(0,j-base),j+1):
                    add(P[l],v,g*gb(base,j-l)*q**(l*(base-j+l)))
        return P
    return rows

def val(p,z):
    a,b=z.numerator,z.denominator
    v,power=p[-1],b
    for c in p[-2::-1]:
        v=c*power-a*v
        power*=b
    return v

def brackets(P):
    roots=[]
    for p in P:
        if p[0]<=0 or p[-1]<=0: return None
        u=np.roots([c/max(p) for c in p[::-1]])
        if np.max(np.abs(u.imag))>1.e-7: return None
        roots.append(np.sort(-u.real))
    roots=np.array(roots)
    ans=[]
    for j,(a,b) in enumerate(zip(roots.max(axis=0)[:-1], roots.min(axis=0)[1:]),1):
        if not 0<a<b: return None
        pair=[Fraction(float(a+(b-a)*t)).limit_denominator(10**6) for t in (0.01,0.99)]
        if not all((-1)**j*val(p,z)>0 for p in P for z in pair): return None
        ans.append(pair)
    return ans

def exact_count(p):
    import sympy as sp
    x=sp.Symbol("x")
    f=sp.Poly.from_list(p[::-1],x,domain=sp.ZZ)
    return f.degree(),f.gcd(f.diff()).degree(),f.count_roots(-sp.oo,0),bool(f.eval(0)==0)

start=monotonic()
shared={}
failures=[]
for q in (2,3,4,5,8,16,64,256):
    rows=engine(q)
    certified=0
    for r in range(7,16):
        bycase={B:rows(B,r) for B in cases}
        if (q,r)==(2,7):
            B=canonical((7,14,28))
            assert bycase[B][0]==[1030792151040,7028075923456,7393928469568,699695305920]
        powers=[q**i for i in range(1+(r-1)//2)]
        scaled=[[c*t for c,t in zip(p,powers)] for pp in bycase.values() for p in pp]
        br=brackets(scaled)
        if br is None:
            missed=0
            for B,P in bycase.items():
                scaledB=[[c*t for c,t in zip(p,powers)] for p in P]
                if brackets(scaledB) is not None:
                    certified+=1
                else:
                    missed+=1
                    for e in (0,1,3,10):
                        weights=[1]
                        for l in range(1,r):
                            weights.append(weights[-1]*(q**(e-l+1)-1)//(q**l-1) if l<=e else 0)
                        p=[sum(w*v[i] for w,v in zip(weights,P)) for i in range(len(P[0]))]
                        cert=exact_count(p)
                        if cert != ((r-1)//2,0,(r-1)//2,False):
                            failures.append((q,B,r,r+len(B)+e,p,cert))
            print("no pooled separator",q,r,"unresolved all-n families",missed,flush=True)
            shared[r]=None
        else:
            certified+=len(cases)
            if r not in shared: shared[r]=br
            elif shared[r] is not None:
                shared[r]=[(max(a,c),min(b,d)) for (a,b),(c,d) in zip(shared[r],br)]
    print("q",q,"certified all-n family/rank pairs",certified,"of",9*len(cases),
          "elapsed",round(monotonic()-start,1),flush=True)
    mul.cache_clear()
for r,br in shared.items():
    if br is not None and all(a<b for a,b in br):
        # Simplest positive rational inside each rigorously root-free gap.
        def simple(a,b):
            k=1
            while (a.numerator*k//a.denominator+1)*b.denominator>=b.numerator*k: k+=1
            return Fraction(a.numerator*k//a.denominator+1,k)
        print("common |t|/q separators",r,[str(simple(a,b)) for a,b in br])
    else:
        print("no common scaled bracket across all q",r)
print("finite Sturm exceptions",failures)
```
