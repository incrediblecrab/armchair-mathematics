```python
from collections import Counter
from fractions import Fraction
from itertools import product
from math import isqrt
import networkx as nx
import sympy as S

u, v, c, a, b = S.symbols("u v c a b", nonnegative=True)
T = a + b
print("Local degree-bound slack, with neighboring sizes 1+u,1+v:",
      S.expand((2+c)*(1+u)*(1+v) - (2+u+v+c)))
print("Biclique balancing slack:",
      S.factor(a/(2+b) + b/(2+a) - 2*T/(T+4)))

# Numerator of 2*p*T/(T+4) - (p/2+r), over denominator 2*(T+4).
def gap_num(p, t, r):
    return S.expand(p*(3*t-4) - 2*r*(t+4))

print("Gap numerators for (p,T,r)=(4+v,4+u,2),(4+v,3,1),(6+v,2,1):",
      gap_num(4+v, 4+u, 2), gap_num(4+v, 3, 1), gap_num(6+v, 2, 1))
print("Exceptional prism: x/(x+1)-2/3 at x=2+u:",
      S.factor((2+u)/(3+u) - S.Rational(2, 3)))

def bag_cycle(s):
    G = nx.Graph()
    for i, size in enumerate(s):
        j = (i+1) % len(s)
        G.add_edges_from(((i, x), (j, y))
                         for x in range(size) for y in range(s[j]))
    return G

def histogram(G):
    return Counter(G.degree(x)*G.degree(y) for x, y in G.edges())

def exact_R(h):
    return sum(count/S.sqrt(q) for q, count in sorted(h.items()))

def lower_R(h):
    # Rational certificate; perfect-square degree products are kept exact.
    total = Fraction()
    for q, count in h.items():
        z = isqrt(q)
        total += (Fraction(count, z) if z*z == q else
                  Fraction(count*isqrt(10**12 // q), 10**6))
    return total

def product_histogram(s, k, a, b):
    p = len(s)
    d = [s[i-1]+s[(i+1) % p] for i in range(p)]
    h = Counter()
    for i, size in enumerate(s):
        j = (i+1) % p
        for layers, shift in ((a, b), (b, a)):
            h[(d[i]+shift)*(d[j]+shift)] += k*layers*size*s[j]
        h[(d[i]+a)*(d[i]+b)] += k*a*b*size
    return h

bare_equalities = []
for a in range(1, 9):
    for b in range(a, 9):
        G = nx.complete_bipartite_graph(a, b)
        r = nx.radius(G)
        assert histogram(G) == Counter({a*b: a*b})
        assert r == (1 if a == 1 else 2) and a*b >= r*r
        if a*b == r*r:
            bare_equalities.append((a, b))
print("Bare biclique equalities for 1 <= a <= b <= 8:", bare_equalities)

tested = 0
near = []
for p in (4, 6):
    for s in product((1, 2), repeat=p):
        if s != min(t[i:]+t[:i] for t in (s, s[::-1]) for i in range(p)):
            continue
        for k in (1, 2):
            B = bag_cycle(s*k)
            assert nx.radius(B) == k*p//2
            for a, b in ((1, 1), (1, 2), (1, 3), (2, 2), (2, 3)):
                G = nx.cartesian_product(B, nx.complete_bipartite_graph(a, b))
                h, r = histogram(G), nx.radius(G)
                assert h == product_histogram(s, k, a, b)
                assert r == k*p//2 + (1 if a == 1 else 2)
                tested += 1
                if lower_R(h) <= r+1:
                    near.append((s, k, (a, b), exact_R(h), r))
                if s == (1, 1, 1, 2) and (a, b) == (1, 1):
                    print("Unequal-bag prism: k, degree-product counts, R, radius:",
                          k, dict(sorted(h.items())), exact_R(h), r)
print("Products checked:", tested)
print("Cases not certified to have R-radius > 1, as (period,k,(a,b),R,radius):", near)
```
