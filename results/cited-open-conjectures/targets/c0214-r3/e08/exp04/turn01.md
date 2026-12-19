```python
from collections import Counter, defaultdict
from fractions import Fraction
from math import factorial

def monomials(chains, shift):
    # Return D! times every monomial coefficient of sum_h chains[h]*binom(t-shift,h).
    D, width = len(chains) - 1, len(chains[0])
    out = [[0] * width for _ in range(D + 1)]
    poly = [1]
    for h, row in enumerate(chains):
        for d, a in enumerate(poly):
            weight = a * (factorial(D) // factorial(h))
            if weight:
                for i, count in enumerate(row):
                    out[d][i] += weight * count
        c = shift + h
        poly = [x - c*y for x, y in zip([0] + poly, poly + [0])]
    return out

def experiment(lam, mu):
    s, r = len(lam), len(mu)
    b = s - r - 1
    full = (1 << b) - 1
    D = sum(lam) - sum(mu)
    den = factorial(D)

    def cells(shape):
        # Row prefixes: shifting both diagrams by the same row offsets preserves inclusion.
        return sum(((1 << a) - 1) << (lam[0]*i) for i, a in enumerate(shape))

    lower, upper = cells(mu), cells(lam)
    states = []
    for mask in range(1 << lam[0]):
        shape = tuple(v for v in range(lam[0], 0, -1) if mask & (1 << (v-1)))
        c = cells(shape)
        if c & lower == lower and c & upper == c:
            states.append((sum(shape), c, len(shape)))
    states.sort()
    n = len(states)
    assert states[0][1] == lower and states[-1][1] == upper
    above = [[] for _ in states]
    below = [[] for _ in states]
    for u, (_, a, _) in enumerate(states):
        for v in range(u+1, n):
            if a & states[v][1] == a:
                above[u].append(v)
                below[v].append(u)

    # Work backwards over the final b labels. Dictionaries count used-base masks.
    W = [{} for _ in states]
    W[-1] = {0: 1}
    totals = [int(u == n-1) for u in range(n)]
    for j in range(b, 0, -1):
        flags = {}
        for a in range(r, s+1):
            for z in range(a, s+1):
                hs = (p+j-b-1 for p in range(a-r+1, z-r+1))
                flags[a, z] = sum(1 << (h-1) for h in hs if 1 <= h <= b)
        new = []
        for u, (_, _, a) in enumerate(states):
            counts = defaultdict(int, W[u])  # Equality is an allowed tail step.
            for v in above[u]:
                flag = flags[a, states[v][2]]
                for used, count in W[v].items():
                    assert used & flag == 0
                    counts[used | flag] += count
            new.append(dict(counts))
        W = new
        totals = [totals[u] + sum(totals[v] for v in above[u]) for u in range(n)]
        assert all(sum(w.values()) == t for w, t in zip(W, totals))

    # q is row mu of (Z-I)^h. Convert used masks to omitted masks here.
    chains, direct = [], []
    q = [1] + [0]*(n-1)
    for h in range(D+1):
        row = [0]*(full+1)
        for k, w in zip(q, W):
            if k:
                for used, count in w.items():
                    row[full ^ used] += k*count
        chains.append(row)
        direct.append([q[-1]])
        q = [sum(q[u] for u in pred) for pred in below]
    assert not any(q)
    C = monomials(chains, b)
    F = [row[0] for row in monomials(direct, 0)]
    assert [sum(row) for row in C] == F
    assert sum(F) == den and sum(v*(2**d) for d, v in enumerate(F)) == n*den

    def coeff(d, A):
        return Fraction(C[d][A], den)

    orders = [next((d for d in range(D+1) if C[d][A]), D+1) for A in range(full+1)]
    singles = [coeff(1, 1 << i) for i in range(b)]
    print("shape", lam, "/", mu, "ideals", n, "degree", D)
    print("total slope", Fraction(F[1], den), "nonpositive nonconstant coefficients",
          [(d, str(Fraction(F[d], den))) for d in range(1, D+1) if F[d] <= 0])
    print("no-omission slope", coeff(1, 0), "singleton slopes", list(map(str, singles)))
    print("counts by (omission size, actual vanishing order)", sorted(Counter(
        (A.bit_count(), v) for A, v in enumerate(orders)).items()))
    print("order violations", [(A, orders[A]) for A in range(full+1)
                               if orders[A] < (A.bit_count()+2)//2])
    if b == 6:
        print("all omitted: degrees 0..4", [str(coeff(d, full)) for d in range(5)])
        print("all omitted: first nonzero degree and coefficient",
              orders[full], coeff(orders[full], full))
        print("all omitted: count at t=7", chains[0][full] + chains[1][full])
    return singles

for m in (1, 2):
    slopes = [experiment((11,8,6,4+e,3,2,1), (7,5,m)) for e in (0,1)]
    delta = [y-x for x,y in zip(*slopes)]
    prediction = [Fraction(-3*v, 1361360) for v in (2+int(m==1), 3, 1)]
    print("m", m, "observed singleton changes", list(map(str, delta)),
          "prediction matches", delta == prediction, flush=True)

experiment(tuple(range(9,0,-1)), (8,1))
```
