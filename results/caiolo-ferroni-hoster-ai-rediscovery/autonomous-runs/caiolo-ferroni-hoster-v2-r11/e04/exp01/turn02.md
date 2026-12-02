```python
from itertools import product, accumulate
from functools import lru_cache
from fractions import Fraction
from math import comb
from collections import Counter

def partitions(n, lo=1):
    if n == 0:
        yield ()
    for i in range(lo,n+1):
        for p in partitions(n-i,i):
            yield (i,)+p

@lru_cache(None)
def gaussian(n,k,s):
    if k==0 or k==n: return 1
    return gaussian(n-1,k,s)+s**(n-k)*gaussian(n-1,k-1,s)

# Each petal is the full projective point set of D + V_i, where the
# summands D,V_1,...,V_l are disjoint coordinate blocks.
def bouquet_flags(h, petals, s):
    @lru_cache(None)
    def f(t):
        n = sum(t)
        if n == 0: return (1,)
        a = [0]*(1<<(n-1))
        a[0] = 1
        for u in product(*(range(v+1) for v in t)):
            m = sum(u)
            if not 0<m<n: continue
            mult = s**((t[0]-u[0])*sum(u[1:]))
            for v,w in zip(t,u):
                mult *= gaussian(v,w,s)
            b = 1<<(m-1)
            for i,c in enumerate(f(u)):
                a[b+i] += mult*c
        return tuple(a)
    out = f((h,)+petals)
    f.cache_clear()
    return out

def subtransform(a,sgn):
    a=list(a)
    for i in range((len(a)-1).bit_length()):
        b=1<<i
        for m in range(len(a)):
            if m&b: a[m]+=sgn*a[m^b]
    return a

@lru_cache(None)
def cone_map(r):
    # Sparse linear map from base weighted flags to [t^i q^j] gamma.
    L=[[Counter() for j in range(r+1)] for i in range(r//2+1)]
    for T in range(1<<(r-1)):
        if T & (T<<1): continue
        I=T
        while True:
            ends=[0]+[k for k in range(1,r+1) if I>>(k-1)&1]+[r+1]
            d=[b-a for a,b in zip(ends,ends[1:])]
            for j,end in enumerate(ends[1:]):
                e=d[:]
                e[j]-=1
                partial=list(accumulate(x for x in e if x))
                K=sum(1<<(v-1) for v in partial[:-1])
                L[T.bit_count()][end-1][K]+=(-1)**((T^I).bit_count())
            if not I: break
            I=(I-1)&T
    return [[[(k,c) for k,c in a.items() if c] for a in row] for row in L]

def cone_polys(f,r):
    beta=subtransform(f,-1)
    W=subtransform(beta[::-1],1)
    G=[[sum(c*W[k] for k,c in a) for a in row] for row in cone_map(r)]
    lim=[0]*len(G)
    for T in range(1<<(r-1)):
        if not T&(T<<1):
            lim[T.bit_count()]+=beta[(len(f)-1)^T]
    assert [row[-1] for row in G]==lim
    return G

def shift(p,s):
    return [sum(c*comb(i,j)*s**(i-j) for i,c in enumerate(p) if i>=j)
            for j in range(len(p))]

def ev(p,q):
    y=0
    for a in reversed(p): y=y*q+a
    return y

def cuts_for_all_q(G,s):
    # A strict constant and leading coefficient, and weak sign on all
    # others in q-s, certify a cut also at q=s and in the normalized limit.
    V=[shift(p,s) for p in G]
    d=len(G)-1
    def good(A,sgn):
        return sgn*A[0]>0 and sgn*A[-1]>0 and all(sgn*c>=0 for c in A)
    if not good(V[0],1) or not good(V[-1],1): return None
    cols=list(zip(*V))
    out=[]
    for exponent in range(-14,max(12,2*s.bit_length()+6)):
        for mantissa in (4,5,6,7):
            t=-Fraction(mantissa*(1<<max(0,exponent)),4*(1<<max(0,-exponent)))
            a,b=t.numerator,t.denominator
            weights=[a**i*b**(d-i) for i in range(d+1)]
            values=[sum(v*w for v,w in zip(col,weights)) for col in cols]
            if good(values,(-1)**(len(out)+1)):
                out.append(t)
                if len(out)==d-1: return tuple(out)
    return None

import sympy as sp
t=sp.symbols('t')
def roots_exact(g):
    P=sp.Poly.from_list(g[::-1],gens=t)
    return int(P.count_roots(-sp.oo,0))

sizes=(2,3,7,31,257,65537)
for r in (4,6,8):
    stats=Counter()
    best={}
    worst_example=None
    misses=[]
    bad=[]
    for h in range(r):
        for petals in partitions(r-h):
            if (h and len(petals)==1) or (not h and max(petals)==1): continue
            for s in sizes:
                G=cone_polys(bouquet_flags(h,petals,s),r)
                cuts=cuts_for_all_q(G,s)
                stats['bases']+=1
                if cuts is not None:
                    stats['all_q_and_limit']+=1
                else:
                    if len(misses)<4: misses.append((h,petals,s))
                    for q in (s,s**2,s**4,s**8,None):
                        g=[p[-1] if q is None else ev(p,q) for p in G]
                        n=roots_exact(g)
                        stats['Sturm_tests']+=1
                        if n<r//2: bad.append((h,petals,s,q,g,n))
                for q in (s,None):
                    g=[p[-1] if q is None else ev(p,q) for p in G]
                    d=r//2
                    for i in range(1,d):
                        # Reciprocal normalized Newton ratio, threshold 1.
                        u=Fraction(g[i-1]*g[i+1]*comb(d,i)**2,
                                   g[i]**2*comb(d,i-1)*comb(d,i+1))
                        key='limit' if q is None else 'k=1'
                        if key not in best or u>best[key][0]:
                            best[key]=(u,h,petals,s,i,cuts)
                if h==1 and petals==(1,r-2) and s==7:
                    worst_example=([ev(p,7) for p in G],[p[-1] for p in G],cuts)
    print("r",r,dict(stats),"first failures of common-cut certificate",misses,
          "sampled root-count failures",bad[:2],flush=True)
    for key,v in best.items(): print("largest reciprocal Newton ratio",key,*v,flush=True)
    print("overlapping-petal example h=1, private dimensions (1,r-2), s=7:",
          "gamma at q=7, limit, all-q cuts",worst_example,flush=True)
```
