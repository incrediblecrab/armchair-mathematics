```python
from fractions import Fraction
from functools import lru_cache
from math import comb, factorial
from random import Random
from time import monotonic

# Isolate cores on which the two-cell interaction actually changes the
# slope. The comparison shape T has inner partition (b-1,mu_2,...).
def vector(L,M):
    r,k = len(L),len(M)
    g = [0]*r
    for i in range(r-2,-1,-1):
        if i<k:
            g[i+1] = -sum(comb(L[j]-M[i]+j-i-1,j-i-1)*g[j]
                          for j in range(i+2,r) if L[j]>=M[i])
        else:
            g[i+1] = (-1)**(i-k)-sum(comb(L[j]+j-i-2,j-i-1)*g[j]
                                     for j in range(i+2,r))
    return g

@lru_cache(maxsize=2048)
def basis(D,m,shift):
    if shift<=0:
        terms = [(-shift,(-1)**(-shift))]
    else:
        terms = [(v,comb(m+shift,m-v)*comb(shift+v-1,v)) for v in range(m+1)]
    lift = [comb(D-m,i) for i in range(D-m+1)]
    out = [0]*(D+1)
    for v,z in terms:
        for i,c in enumerate(lift,v):
            out[i] += z*c
    return tuple(out)

def kernels(L,M,g):
    b,k = L[0],len(M)
    tail = [0]*b
    for j in range(2,len(L)):
        if g[j]:
            v = basis(b-1,L[j]-1,j-k)
            tail = [a+g[j]*c for a,c in zip(tail,v,strict=True)]
    A = [comb(b,i)+(tail[i] if i<b else 0)-(tail[i-1] if i else 0)
         for i in range(b+1)]
    C = (-1)**(k-1)*g[1]
    B = A.copy()
    B[k-1] += C
    B[k] -= C
    return A,B,C

@lru_cache(maxsize=2048)
def beta_weights(b,k,e,h):
    I,J = h+k,b+e-1-k
    return ([factorial(I+b-i)*factorial(J+i) for i in range(b+1)],
            factorial(I+J+b+1))

@lru_cache(maxsize=2048)
def correction(b,e,h):
    # Integrating (x-y) against x^X y^Y gives
    # (X-Y) X!Y!/(X+Y+2)!. Here X-Y=h; after multiplication
    # by y^(h+1) the difference is -1. Thus the sign of the
    # actual slope difference is the sign of C for EVERY arm pair.
    X,Y = b+e+h-2,b+e-2
    return (Fraction(h*factorial(X)*factorial(Y),factorial(X+Y+2))
            + Fraction(factorial(X)*factorial(Y+h+1),factorial(X+Y+h+3)))

def slopes(b,k,A,C,e,h):
    w,den = beta_weights(b,k,e,h)
    base = Fraction(sum(x*y for x,y in zip(A,w,strict=True)),den)
    return base+C*correction(b,e,h),base

L0,M0 = (5,4,2,1),(2,)
A0,B0,C0 = kernels(L0,M0,vector(L0,M0))
z,t = slopes(5,1,A0,C0,2,2)
assert z==Fraction(8663,6126120)
print("reference",L0,M0,"A",A0,"B",B0,"interaction integer",C0,
      "full and clipped slopes",z,t,flush=True)

rng = Random(7102026)
def sample():
    b = rng.randint(15,100)
    r = rng.randint(6,min(b,40))
    k = rng.randint(1,r-2)
    L = (b,b-1)+tuple(sorted(rng.sample(range(1,b-1),r-2),reverse=True))
    M = []
    for i in range(k):
        hi = min(L[i+2],M[-1]-1 if i else b-2)
        lo = k-i
        if rng.randrange(2):
            lo = max(lo,hi-3)
        M.append(rng.randint(lo,hi))
    return L,tuple(M)

arms = ((2,2),(2,16),(16,2),(2,80),(80,2),(16,16),
        (32,32),(8,56),(56,8),(20,44),(44,20))
start = monotonic()
seen = set()
negC = posC = zeroC = certified = reductions = 0
least = strongest = None
while negC+posC<10000 and monotonic()-start<160:
    L,M = sample()
    if (L,M) in seen:
        continue
    seen.add((L,M))
    b,k = L[0],len(M)
    g = vector(L,M)
    if g[1]==0:
        zeroC += 1
        continue
    A,B,C = kernels(L,M,g)
    negC += C<0
    posC += C>0
    certified += min(A+B)>=0 and max(A+B)>0
    if C>0 and min(A+B)>=0:
        continue
    for e,h in arms:
        val,base = slopes(b,k,A,C,e,h)
        assert base>0
        reductions += val<base
        if val<=0:
            s = b+e
            print("NEEDS STRICT-CHAIN CHECK",tuple(range(s+h,s,-1))+(s,s-1)+L[2:],
                  tuple(range(s+h-2,s-2,-1))+M,"slope",val,flush=True)
            raise SystemExit
        item = val/base,L,M,e,h,C,val,base
        if least is None or item<least:
            least = item
        if strongest is None or abs(C)>abs(strongest[0]):
            strongest = C,L,M
print("distinct cores scanned",len(seen),"zero interactions skipped",zeroC,
      "genuine interactions",negC+posC,"negative C",negC,"positive C",posC,
      "all-length positive slope certificates",certified,
      "strict finite slope reductions checked",reductions,flush=True)
print("smallest full/clipped slope ratio and (core L,M,e,h,C,full,clipped)",least,flush=True)
print("largest absolute interaction integer among reduction cases",strongest,
      "seconds",round(monotonic()-start,1),flush=True)
```
