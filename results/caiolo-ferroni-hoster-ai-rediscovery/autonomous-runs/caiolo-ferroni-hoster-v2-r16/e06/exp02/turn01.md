```python
from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import comb

def explicit_test(q):
    m = 8*q//9
    n = q*m
    assert n >= 5
    graphs, covered = [], set()
    sizes = Counter()
    for a,b,c,d in product(range(q), repeat=4):
        H = tuple(x*m+y for x in range(q)
                  if (y := (((a*x+b)*x+c)*x+d) % q) < m)
        sizes[len(H)] += 1
        if len(H) >= 4:
            graphs.append(H)
            for T in combinations(H, 4):
                assert T not in covered
                covered.add(T)
    assert len(covered) == comb(q,4)*m**4
    uncovered = [T for T in combinations(range(n),4) if T not in covered]
    blocks = graphs + uncovered
    assert max(map(len,blocks)) < n
    assert sum(comb(len(H),4) for H in blocks) == comb(n,4)

    # Count hyperplanes above each labeled flat of ranks 0 through 3.
    through = Counter()
    for H in blocks:
        for k in range(4):
            through.update(combinations(H,k))
    flats = [list(combinations(range(n),k)) for k in range(4)]

    # From the definitions the twisted kernel is U^{-1}T, where
    # U_d=(-x)^d and T_d=(-1)^d. Hence D H*=U with
    # D=(xU-T)/(x-1), i.e. D_d=(-1)^d(1+x+...+x^d).
    def value(x):
        D = [(-1)**d * sum(x**i for i in range(d+1)) for d in range(6)]
        h = {}
        for k in range(4):
            for F in flats[k]:
                h[F] = (-x)**(5-k) - D[5-k] - through[F]*D[4-k]
        # The top entry and every hyperplane entry of the top column are 1.
        for j in (3,2,1):
            for W in flats[j]:
                for k in range(j):
                    term = D[j-k]*h[W]
                    for F in combinations(W,k):
                        h[F] -= term
        return h[()]

    A,C,h1 = value(0),value(-1),value(1)
    B,rem = divmod(h1-16*A-C,4)
    assert rem == 0
    poly = (A,4*A+B,6*A+2*B+C,4*A+B,A)
    for x in (-2,2):
        assert value(x) == sum(v*x**i for i,v in enumerate(poly))

    def V(s):
        return (comb(s-1,3),4*comb(s,3)-2*s+3,comb(s,2)-1)
    hist = Counter(map(len,blocks))
    assert (A,B,C) == tuple(sum(count*V(s)[i] for s,count in hist.items())
                             -V(n)[i] for i in range(3))
    print("q,m,n =", (q,m,n), "raw graph histogram =", sorted(sizes.items()),
          "uncovered =", len(uncovered), "hyperplanes =", sorted(hist.items()))
    print("gamma =", (A,B,C), "H* ascending =", poly,
          "G(-1) =", A-B+C, "discriminant =", B*B-4*A*C,
          "R =", Fraction(B*B,4*A*C))

for q in (3,5,7):
    explicit_test(q)
```
