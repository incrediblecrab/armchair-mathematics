```python
from functools import cache
from math import comb
import sys
import sympy as sp

sys.set_int_max_str_digits(0)

@cache
def phi(h):
    # Gamma polynomial of 1+x+...+x^h.
    return tuple((-1)**k*comb(h-k,k) for k in range(h//2+1))

def product(a,b,sgn):
    c = [0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            c[i+j] += x*y
    return tuple(sgn*x for x in c)

def pencil(r,n,q,C):
    # Compress incidence products by summing over upper flats of each rank.
    # Z_ij counts rank-j extensions of a fixed rank-i flat, Z_ir=1.
    # From the definitions, H* = B^{-1} Z_{-x}, where
    # (Z_t)_ij=t^(j-i) Z_ij and B_ij=(-1)^(j-i) [j-i+1]_x Z_ij.
    # Back-substitute its last column in the gamma basis.
    g = [None]*r
    for i in reversed(range(r)):
        d = r-i
        a = [(-1)**(d+1)*v for v in phi(d-1)]
        slope = [0]*len(a)
        for h in range(1,d):
            w = product(phi(h),g[i+h],(-1)**(h+1))
            if i:
                z = C(n-i,h)
            else:
                z = C(n,h)-C(n-2,h)
                dz = C(n-2,h)-C(n-1,h)
                for k,v in enumerate(w):
                    slope[k] += dz*v
            for k,v in enumerate(w):
                a[k] += z*v
        g[i] = a
    return lambda m: tuple(v+m*w for v,w in zip(g[0],slope))

def sign_at(g,p,shift):
    # Sign of gamma(-p/2^shift), by homogeneous integer Horner evaluation.
    v = g[-1]
    for j in range(1,len(g)):
        v = (g[-1-j] << (shift*j))-p*v
    return (v>0)-(v<0)

def separators(a,b):
    # k-1 ordered points of alternating, equal strict signs for both
    # endpoints suffice: use 0 and the leading sign at -infinity as well.
    k = len(a)-1
    assert min(a)>0 and min(b)>0
    lo = min(g[0].bit_length()-g[1].bit_length() for g in (a,b))-2
    hi = max(g[-2].bit_length()-g[-1].bit_length() for g in (a,b))+2
    for precision in (2,4,6,8,10):
        needed = 1
        for e in range(lo,hi+1):
            shift = max(0,precision-e)
            for i in range(1 << precision,2 << precision):
                p = i << max(0,e-precision)
                want = (-1)**needed
                if sign_at(a,p,shift)==want and (a==b or sign_at(b,p,shift)==want):
                    needed += 1
                    if needed==k:
                        return precision
    return None

def exact_singleton(r,n,q,m,g):
    t = sp.Symbol("t")
    p = sp.Poly.from_list(list(reversed(g)),t,domain=sp.ZZ)
    intervals = p.intervals(sup=0)
    count = sum(mult for _,mult in intervals)
    if count!=p.degree():
        h = [sum(v*comb(r-1-2*j,i-j) for j,v in enumerate(g)
                 if 0<=i-j<=r-1-2*j) for i in range(r)]
        print("COUNTEREXAMPLE pencil (r,n,q,m)",(r,n,q,m),
              "gamma ascending",g,"H* ascending",h,
              "exact nonpositive-root isolations and multiplicities",intervals,
              "gamma degree",p.degree(),flush=True)
        raise SystemExit

def gaussians(q):
    @cache
    def C(n,j):
        if j<0 or j>n:
            return 0
        if not j:
            return 1
        return C(n,j-1)*(q**(n-j+1)-1)//(q**j-1)
    return C

for r,target in [(6,(9765,81252,78335)),(7,(615195,6600833,11353866,1747565)),
                 (8,(78129765,1028611482,2664469394,1135520084))]:
    assert pencil(r,r,2,gaussians(2))(1)==target

qs = (2,3,4,5,7,8,9,16,31,64,257,65537)
Cs = {q:gaussians(q) for q in qs}
tot_pairs = tot_triples = tot_splits = tot_sturm = 0
finest = 0
for r in (*range(9,25),28,32,40,48,64):
    orders = qs if r<=24 else (2,3,8,31,257) if r<=40 else (2,3,8)
    pairs = triples = splits = sturm = 0
    for q in orders:
        for n in (r,r+1,r+5,2*r):
            at = pencil(r,n,q,Cs[q])
            todo = [(1,q-1)]
            while todo:
                l,h = todo.pop()
                a,b = at(l),at(h)
                prec = separators(a,b)
                if prec is not None:
                    finest = max(finest,prec)
                elif l<h:
                    mid = (l+h)//2
                    todo.extend(((l,mid),(mid+1,h)))
                    splits += 1
                else:
                    exact_singleton(r,n,q,l,a)
                    sturm += 1
            pairs += 1
            triples += q-1
    tot_pairs += pairs
    tot_triples += triples
    tot_splits += splits
    tot_sturm += sturm
    print("r",r,"(q,n) pairs",pairs,"admissible triples",triples,
          "interval splits",splits,"singleton exact isolations",sturm,flush=True)
print("TOTAL pairs, triples, splits, singleton isolations, finest grid exponent:",
      tot_pairs,tot_triples,tot_splits,tot_sturm,finest)
```
