```python
from collections import defaultdict
from functools import lru_cache
from math import comb, gcd
import sympy as sp

# Test an all-powers certificate for this same triangle:
# (1+z)^t H(z) = (1+z)^h [u^B](1+u)^r Q(z,1+z+u),
# Q(z,v) = sum_m bin(t,m) bin(s,s+t-E-m) z^m v^(t-m).
# Q(z,1)=[w^E](w+1)^s(w+z)^t. If the identity holds, stability
# under coefficient extraction predicts that H has only nonpositive roots.

full = [
    [(0,0,0,0),(0,0,1,0),(0,1,1,0),(0,1,0,1)],
    [(1,0,0,0),(0,0,1,0),(0,0,0,1),(0,0,1,1),(0,0,0,2)],
    [(1,1,0,1),(1,0,0,0),(1,0,1,0),
     (0,0,1,0),(0,0,2,0),(0,0,1,1),(0,0,2,1)],
]  # E,B,C,D in the three Ptolemy numerators; A=E+r-B
red = [
    [(0,0,0),(0,1,1),(0,1,0)],
    [(1,0,0),(0,0,1),(0,0,0)],
    [(0,0,1),(1,0,0),(1,1,0)],
]  # E,B,i in the independent reduced expansion of turn 2

def expand(factors, powers):
    out = {(0,)*len(factors[0][0]): 1}
    for terms, n in zip(factors, powers):
        for _ in range(n):
            new = defaultdict(int)
            for exp, w in out.items():
                for v in terms:
                    new[tuple(a+b for a,b in zip(exp,v))] += w
            out = new
    return out

def binom(n,k):
    return comb(n,k) if 0 <= k <= n else 0

def times_binomial(coeff, k):
    out = [0]*(len(coeff)+k)
    for i,w in enumerate(coeff):
        for j in range(k+1):
            out[i+j] += w*comb(k,j)
    while out and out[-1] == 0:
        out.pop()
    return out

z = sp.Symbol("z")
@lru_cache(None)
def sturm_check(primitive):
    p = sp.Poly.from_list(list(reversed(primitive)), z, domain=sp.ZZ)
    q = p.sqf_part()
    return q.degree() == 0 or q.count_roots(-sp.oo, sp.oo) == q.degree()

triples = profiles = 0
for n in range(8):
    for r in range(n+1):
        for s in range(n-r+1):
            t = n-r-s
            triples += 1
            by_EB = defaultdict(dict)
            for (E,B,i),w in expand(red,(r,s,t)).items():
                by_EB[E,B][i] = w
            rebuilt = defaultdict(int)
            for (E,B),weights in by_EB.items():
                profiles += 1
                g,f,h = r+t-B,s+t-E,s+t+B-E
                H = [weights.get(i,0) for i in range(max(weights)+1)]
                P = [0]*(t+1)
                for m in range(t+1):
                    q = comb(t,m)*binom(s,s+t-E-m)
                    for k in range(t-m+1):
                        w = q*comb(t-m,k)*binom(r,B-k)
                        for j in range(t-m-k+1):
                            P[m+j] += w*comb(t-m-k,j)
                assert times_binomial(H,t) == times_binomial(P,h), (r,s,t,E,B)
                assert sturm_check(tuple(w//gcd(*H) for w in H)), (r,s,t,E,B,H)
                for i,w in weights.items():
                    assert 0 <= i <= h
                    for j in range(g+1):
                        for k in range(f+1):
                            rebuilt[E,B,i+j,h-i+k] += w*comb(g,j)*comb(f,k)
            assert rebuilt == expand(full,(r,s,t)), (r,s,t)

print("Total degree <= 7:", triples, "triples;", profiles, "nonempty profiles.")
print("All coefficient-extraction identities and all full numerator tables agree exactly.")
print("Every H passed an exact square-free Sturm count;", sturm_check.cache_info().currsize,
      "distinct primitive coefficient lists.")
```
