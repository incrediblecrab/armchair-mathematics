```python
from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import combinations
from math import comb

# Replace the prefix-disjointness test by a telescoping identity.
# Both A-B and sum_{x=1}^b (2s)^(x-1) - (A-B) are now given as
# explicit sums of monomials s^k (1-s)^d with positive integer weights.
def masses(T, M):
    e, p = len(T)+1, len(M)
    g = {}
    for i in range(e, p+1, -1):
        u, row = 1, {}
        for x in range(1, T[i-2]+1):
            row[x] = u
            u += g.get(x, 0)
        g = row
    seed = tuple(g.values())
    live, complement = Counter(), Counter()
    for x, v in g.items():
        complement[x-1, 0] += (1 << (x-1))-v

    cuts = []
    for d, i in enumerate(range(p+1, 1, -1)):
        a, b = M[i-2], T[i-2]
        for x, v in g.items():
            if x < a:
                live[x-1-d, d] += v
        row, u = {}, 0
        for x in range(a, b+1):
            if u:
                row[x] = u
            u += g.get(x, 0)
        assert b > max(g, default=0)
        h = row.get(b, 0)
        cuts.append((b, h))
        complement[b-1-d, d] += h
        g = row
    for x, v in g.items():
        live[x-1-p, p] += v
    for c in (live, complement):
        assert all(v >= 0 and min(k,d) >= 0 for (k,d),v in c.items() if v)
    return seed, cuts, +live, +complement

def power(c, n):
    out = [0]*(n+1)
    for (k,d), v in c.items():
        for j in range(d+1):
            out[k+j] += (-1)**j*comb(d,j)*v
    return tuple(out)

def check(T,M):
    seed, cuts, live, complement = masses(T,M)
    n = T[0]-1
    signed = Counter({(k,0):v for k,v in enumerate(seed)})
    for d,(b,h) in enumerate(cuts):
        signed[b-1-d,d] -= h
    assert power(live,n) == power(signed,n)
    assert power(live+complement,n) == tuple(
        (1<<k) if k<len(seed) else 0 for k in range(n+1))

@cache
def half(i,j):
    n = i+j-1
    return Fraction(sum(comb(n,k) for k in range(i,n+1)),
                    (1<<n)*i*comb(n,i))

@cache
def positive_moment(i,j):
    v = half(i,j)-2*half(i+1,j)
    assert v>0
    return v

def positive_certificate(L,M):
    seed,_,live,comp = masses(L[1:],M)
    b,p,W = len(seed),len(M),L[0]
    # Integrate separately on s<=1/2 and s>=1/2. Every summand is positive.
    terms = [(1<<b)*half(p+b+1,W-p), half(W-p,p+1)]
    terms += [c*positive_moment(p+k+1,W-p+d) for (k,d),c in comp.items()]
    terms += [c*positive_moment(W-p+d,p+k+1) for (k,d),c in live.items()]
    assert min(terms)>0
    return len(terms),sum(terms)

def inners(T,p,M=()):
    j = len(M)
    if j==p:
        yield M
        return
    hi = min(T[j],M[-1]-1) if M else T[0]
    for b in range(p-j,hi+1):
        yield from inners(T,p,M+(b,))

for n in range(2,10):
    ct = 0
    for k in range(n):
        for low in combinations(range(n-1,0,-1),k):
            T = (n,)+low
            for p in range(len(T)):
                for M in inners(T,p):
                    check(T,M)
                    ct += 1
    print("lambda_2",n,"symbolic telescoping identities verified for",ct,
          "tail/inner pairs and arbitrary lambda_1>lambda_2",flush=True)

for L,M,ref in [
    ((14,13,12,11,10,9,8,7,6,5,4,3,1),(3,1),Fraction(71011,2433740400)),
    ((20,17,14,12,9,7,5,4,1),(16,11,7,6,2),Fraction(278077,334267483550)),
    ((48,33,27,24,17,15,12,8,5,2),(30,24,11,7,4),
     Fraction(57607865268846129169,3337846995450651735270430411200)),
    ((96,81,62,54,39,25,18,14,9,6,2),(76,57,51,34,20),
     Fraction(31470825967277,28107928255780722826213436700))]:
    count,val = positive_certificate(L,M)
    assert val == ref
    print("width",L[0],"positive rational summands",count,
          "sum",val,"matches full interpolation",flush=True)
```
