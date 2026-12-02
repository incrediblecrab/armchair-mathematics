```python
from functools import lru_cache
from itertools import accumulate
from collections import Counter
from fractions import Fraction
from math import comb
import sympy as sp

# A restriction meeting every projective line in at least two points
# retains exactly the ambient flats of rank >= 2, identified by span.
# Hence only flags containing rank 1 change, by the factor N/V.
# Double counting point-line incidences gives 2V/(s+1) <= N <= V.
@lru_cache(None)
def gaussian(n,k,s):
    if k==0 or k==n: return 1
    return gaussian(n-1,k,s)+s**(n-k)*gaussian(n-1,k-1,s)

def pg_flags(r,s):
    f=[]
    for mask in range(1<<(r-1)):
        last=r
        a=1
        for i in reversed(range(1,r)):
            if mask>>(i-1)&1:
                a*=gaussian(last,i,s)
                last=i
        f.append(a)
    return f

def mob(a,sign):
    a=list(a)
    for i in range((len(a)-1).bit_length()):
        b=1<<i
        for j in range(len(a)):
            if j&b: a[j]+=sign*a[j^b]
    return a

@lru_cache(None)
def cone_map(r):
    L=[[Counter() for _ in range(r+1)] for _ in range(r//2+1)]
    for T in range(1<<(r-1)):
        if T&(T<<1): continue
        I=T
        while True:
            ends=[0]+[k for k in range(1,r) if I>>(k-1)&1]+[r+1]
            d=[b-a for a,b in zip(ends,ends[1:])]
            for j,end in enumerate(ends[1:]):
                e=d[:]
                e[j]-=1
                P=list(accumulate(v for v in e if v))
                K=sum(1<<(v-1) for v in P[:-1])
                L[T.bit_count()][end-1][K]+=(-1)**((T^I).bit_count())
            if not I: break
            I=(I-1)&T
    return [[tuple((k,c) for k,c in col.items() if c) for col in row] for row in L]

def cone(f,r):
    beta=mob(f,-1)
    w=mob(beta[::-1],1)
    G=[[sum(w[k]*c for k,c in col) for col in row] for row in cone_map(r)]
    lim=[0]*len(G)
    for T in range(1<<(r-1)):
        if not T&(T<<1): lim[T.bit_count()]+=beta[(len(f)-1)^T]
    assert [row[-1] for row in G]==lim
    return G

def shift(p,s):
    return [sum(c*comb(i,j)*s**(i-j) for i,c in enumerate(p) if i>=j)
            for j in range(len(p))]

def common_cuts(Gs,s):
    d=len(Gs[0])-1
    cols=[]
    for G in Gs:
        V=[shift(p,s) for p in G]
        if any(min(V[i])<0 or min(V[i][0],V[i][-1])<=0 for i in (0,-1)):
            return None
        cols.extend(zip(*V))
    out=[]
    for e in range(-12,s.bit_length()+8):
        for m in range(32,64):
            u=-Fraction(m*(1<<max(e,0)),32*(1<<max(-e,0)))
            a,b=u.numerator,u.denominator
            weights=[a**i*b**(d-i) for i in range(d+1)]
            sign=(-1)**(len(out)+1)
            if all(sign*sum(w*c for w,c in zip(weights,col))>0 for col in cols):
                out.append(u)
                if len(out)==d-1: return tuple(out)
    return None

def evalp(p,q):
    a=0
    for v in p[::-1]: a=a*q+v
    return a

fields=sorted({int(p)**k for p in sp.primerange(2,100) for k in range(1,8)
               if p**k<=100} | {127,256,257,1024,4093,65537,1048576})
x=sp.symbols('x')
for r in (4,6,8):
    common=0
    miss=[]
    examples=[]
    for s in fields:
        f=pg_flags(r,s)
        V=gaussian(r,1,s)
        lo=cone([(2 if I&1 else s+1)*v for I,v in enumerate(f)],r)
        hi=cone(f,r)
        cuts=common_cuts([lo,hi],s)
        if cuts:
            common+=1
        else:
            miss.append((s,common_cuts([lo],s),common_cuts([hi],s)))
        if s in (2,7,257,65537): examples.append((s,cuts))
        # Explicit nonuniform double-blocking set: union of the r
        # coordinate hyperplanes. A line not contained in any must
        # meet at least two of them, since their intersection is empty.
        if s==7:
            N=V-(s-1)**(r-1)
            assert all(v%V==0 for I,v in enumerate(f) if I&1)
            actual=cone([v//V*N if I&1 else v for I,v in enumerate(f)],r)
            a=Fraction((s+1)*N-2*V,(s-1)*V)
            assert all(Fraction(lo[i][j],s+1)*(1-a)+a*hi[i][j]==v
                       for i,row in enumerate(actual) for j,v in enumerate(row))
            samples={}
            for q in (7,49,None):
                g=[p[-1] if q is None else evalp(p,q) for p in actual]
                n=sp.Poly.from_list(g[::-1],gens=x).count_roots(-sp.oo,0)
                samples[str(q)]=(g,int(n))
            print("coordinate-hyperplane union",r,s,"points",N,"of",V,
                  "finite and limiting gamma vectors with exact negative root counts",samples,
                  flush=True)
    print("rank",r,"fields with simultaneous all-density, all-q and limit certificate",
          common,"of",len(fields),"example cuts",examples,"misses",miss[:8],flush=True)
```
