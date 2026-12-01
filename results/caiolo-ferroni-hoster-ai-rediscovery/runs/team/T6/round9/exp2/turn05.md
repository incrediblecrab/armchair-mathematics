```python
from functools import cache
from itertools import product
from math import comb, factorial, gcd
from fractions import Fraction

# Independent reconstruction from rank-selected flags (Theorem 4.9).
@cache
def G(n,k,z):
    if k==0 or k==n:
        return 1
    return G(n-1,k-1,z)+z**k*G(n-1,k,z)

@cache
def span(h,k,s):
    return comb(sum(s**l for l in range(h)),k)-sum(
        G(h,j,s)*span(j,k,s) for j in range(h))

def flags(r,lower):
    f = [0]*(1<<max(0,r-1))
    f[0] = 1
    for m,n,sub in lower:
        offset = 1<<(m-1)
        assert len(sub)==offset
        for mask,c in enumerate(sub):
            f[offset+mask] += n*c
    return tuple(f)

@cache
def proper(i,k,q):
    return flags(i+k,((j+l,G(i,j,q)*comb(k,l),proper(j,l,q))
                      for j in range(i+1) for l in range(k+1)
                      if 0<j+l<i+k))

@cache
def allowed(a,h,i,k,s):
    return sum(G(h,j,s)*span(j,k,s)
               for j in range(max(0,k+i-a+1),min(k,h)+1))

@cache
def full(a,h,q,s):
    low = [(a+j,G(h,j,s),full(a,j,q,s)) for j in range(h)]
    for i in range(a):
        for k in range(h+a-i):
            if i+k:
                n = allowed(a,h,i,k,s)
                if n:
                    low.append((i+k,G(a,i,q)*n,proper(i,k,q)))
    return flags(a+h,low)

def gamma(a,b,q,s):
    D = a+b-1
    f = list(full(a,b,q,s))
    for j in range(D):
        bit = 1<<j
        for mask in range(1<<D):
            if mask&bit:
                f[mask] -= f[mask^bit]
    g = [0]*(D//2+1)
    for S in range(1<<(D-1)):
        if not (S & (S<<1)):
            g[S.bit_count()] += f[((1<<D)-1)^S]
    return g

# Exact interpolation. The q part of any flag has degree <= binom(a,2).
# If h is the first full-P flat's Q-rank (append the top if necessary),
# the s degree is <= (h-1)(h+a-1) + binom(b,2)-binom(h,2) for h>=1:
# the subset count has degree <= (h-1)k, and the rest is a subspace flag.
# For h=0 only the subspace flag contributes. Hence deg_s <= (b-1)(b+a-1).
@cache
def basis(d):
    p = [1]
    result = []
    for i in range(d+1):
        result.append(tuple(c*(factorial(d)//factorial(i)) for c in p))
        p = [(p[j-1] if j else 0)-(i*p[j] if j<len(p) else 0)
             for j in range(len(p)+1)]
    return result

def transform(vals):
    # Return d! times the monomial coefficient vector, at nodes 0,...,d.
    d = len(vals)-1
    out = [0]*(d+1)
    for row in basis(d):
        for j,c in enumerate(row):
            out[j] += c*vals[0]
        vals = [y-x for x,y in zip(vals,vals[1:])]
    return out

cuts = {2:[Fraction(1,2)],3:[Fraction(1,8),Fraction(1,2)],
        4:[Fraction(1,24),Fraction(1,5),Fraction(4,3)]}
pools = {d:set() for d in cuts}
def ev(row,x):
    n,h = x.numerator,x.denominator
    return sum(c*(-n)**i*h**(len(row)-1-i) for i,c in enumerate(row))

for a,b in product((3,4,5),repeat=2):
    Q,S = comb(a,2),(b-1)*(a+b-1)
    vals = [[gamma(a,b,x+2,y+2) for y in range(S+1)] for x in range(Q+1)]
    d = len(vals[0][0])-1
    cs = []
    for ell in range(d+1):
        sy = [transform([g[ell] for g in row]) for row in vals]
        cs.append([transform([row[j] for row in sy]) for j in range(S+1)])
    scale = factorial(Q)*factorial(S)
    for q,s in [(64,8),(2,64),(64,64)]:
        assert [sum((q-2)**i*(s-2)**j*c for j,row in enumerate(x)
                    for i,c in enumerate(row)) for x in cs] == [
                        scale*c for c in gamma(a,b,q,s)]
    for i,j in product(range(Q+1),range(S+1)):
        row = tuple(x[j][i] for x in cs)
        if any(row):
            assert min(row)>0
            div = gcd(*row)
            pools[d].add(tuple(c//div for c in row))

# Enclose each ordered root magnitude uniformly over all shifted parameter
# monomials, hence over all nonzero nonnegative combinations of these rows.
scale = 120000
for d,rows in pools.items():
    assert len(rows)=={2:29,3:402,4:635}[d]
    cuts_int = [int(x*scale) for x in cuts[d]]
    assert [Fraction(x,scale) for x in cuts_int]==cuts[d]
    lower,upper = [None]*d,[0]*d
    for row in rows:
        last = 2*scale
        while (-1)**d*ev(row,Fraction(last,scale))<=0:
            last *= 2
        ends = [0]+cuts_int+[last]
        for j,(lo,hi) in enumerate(zip(ends,ends[1:])):
            assert (-1)**j*ev(row,Fraction(lo,scale))>0
            assert (-1)**j*ev(row,Fraction(hi,scale))<0
            while hi-lo>1:
                mid = (lo+hi)//2
                sig = (-1)**j*ev(row,Fraction(mid,scale))
                if sig==0:
                    lo=hi=mid
                elif sig>0:
                    lo=mid
                else:
                    hi=mid
            lower[j] = lo if lower[j] is None else min(lower[j],lo)
            upper[j] = max(upper[j],hi)
    gap = min(Fraction(lower[j+1],upper[j]) for j in range(d-1))
    print("Gamma degree",d,"rows",len(rows),"ordered magnitude bounds /",scale,
          list(zip(lower,upper)),"uniform adjacent magnitude ratio >=",gap,flush=True)
```
