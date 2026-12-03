```python
from collections import Counter
from fractions import Fraction as F
from math import prod

def polynomial_counts(q, k):
    # Exponents in the cyclic group F_(q^k)^*: Frobenius is a -> q*a,
    # inversion is a -> -a. Exponent zero (eigenvalue 1) is handled separately.
    N = q**k - 1
    seen = set()
    paired = selfrec = 0
    for a in range(1, N):
        if a in seen:
            continue
        orbit = set()
        x = a
        while x not in orbit:
            orbit.add(x)
            x = q*x % N
        seen.update(orbit)
        if len(orbit) == k:
            if -a % N in orbit:
                selfrec += 1
            else:
                paired += 1
    assert paired % 2 == 0
    return paired // 2, selfrec

def so_order(r, q):
    if r == 0:
        return 1
    return q**(r*(r-1)) * (q**r-1) * prod(q**(2*i)-1 for i in range(1, r))

def block_order(kind, m, Q):
    sign = 1 if kind == "GL" else -1
    return Q**(m*(m-1)//2) * prod(Q**i - sign**i for i in range(1, m+1))

def experiment(n, q):
    factors = []
    for k in range(1, n+1):
        pairs, selfrec = polynomial_counts(q, k)
        factors.extend([("GL", k)] * pairs)
        if k % 2 == 0:
            factors.extend([("GU", k//2)] * selfrec)
        else:
            assert selfrec == 0

    shapes = Counter()
    def visit(start, remaining, blocks):
        shapes[remaining, blocks] += 1  # fill remaining rank with the split 1-eigenspace
        for j in range(start, len(factors)):
            kind, d = factors[j]
            step = 1 if kind == "GL" else 2
            for m in range(step, remaining//d+1, step):
                visit(j+1, remaining-d*m, blocks+((kind, d, m),))
    visit(0, n, ())

    terms = []
    by_r = [F(0) for _ in range(n+1)]
    order = so_order(n, q)
    print(f"\n(n,q)=({n},{q}); degree={prod(q**i+1 for i in range(1,n))}; |G|={order}")
    print("r  blocks(kind,d,m)  polynomial choices  b  fixed proportion")
    for (r, blocks), choices in sorted(shapes.items()):
        C = so_order(r, q) * prod(block_order(kind, m, q**d) for kind, d, m in blocks)
        b = 2 if r == 0 and any(kind == "GL" and d % 2 for kind, d, m in blocks) else 1
        term = F(choices * b * (C & -C)**2, C)
        assert (order * term).denominator == 1
        print(r, blocks, choices, b, term)
        terms.append(term)
        by_r[r] += term

    if (n, q) == (4, 2):
        assert sorted(terms) == sorted(map(F, ("4096/42525", "1/7", "1/15",
                                               "8/81", "64/1215", "4/75")))
    fixed = sum(terms)
    delta = 1 - fixed
    assert 0 <= delta <= 1
    print("fixed contributions by r=0,...,n:", ", ".join(map(str, by_r)))
    print("F =", fixed, "delta =", delta, "derangements =", order*delta)
    print("delta - 89/325 =", delta-F(89,325))

for n, q in ((4, 2), (4, 4), (5, 2)):
    experiment(n, q)
```
