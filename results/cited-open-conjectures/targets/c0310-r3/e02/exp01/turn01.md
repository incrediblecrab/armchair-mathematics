```python
from fractions import Fraction
from functools import cache
from itertools import accumulate, combinations, permutations
from math import comb, factorial, prod

GAPS = (2, 4, 8, 16, 32)
SHIFTS = (0, 1, 3)

def det(A):
    r = len(A)
    sign = prev = 1
    for k in range(r - 1):
        if not A[k][k]:
            s = next((i for i in range(k + 1, r) if A[i][k]), None)
            if s is None:
                return 0
            A[k], A[s] = A[s], A[k]
            sign = -sign
        row = A[k]
        pivot = row[k]
        for i in range(k + 1, r):
            v = A[i]
            w = v[k]
            for j in range(k + 1, r):
                v[j] = (pivot * v[j] - w * row[j]) // prev
        prev = pivot
    return sign * A[-1][-1]

def interpolate(values):
    # Integer monomial coefficients from values at 0,1,...,m.
    newton = []
    while values:
        newton.append(values[0])
        h = len(newton)
        values = [(y - x) // h for x, y in zip(values, values[1:])]
    p = [newton[-1]]
    for i in range(len(newton) - 2, -1, -1):
        p = ([newton[i] - i * p[0]]
             + [p[j-1] - i * p[j] for j in range(1, len(p))]
             + [p[-1]])
    return p

@cache
def paired(n, q):
    # Set S=a+b=1, U=ab=q, pairing h with n+1-h in (8.4).
    s = n + 1
    return (s // 2 if n % 2 else 1) * prod(
        h * (s-h) + (s-2*h)**2 * q for h in range(1, n//2 + 1)
    )

@cache
def original(n, t):
    return prod(h + (n+1-h)*t for h in range(1, n+1))

def half_coefficients(g, D):
    m = D // 2
    F = [0] * (m + 1)
    for j, v in enumerate(g):
        b = 1
        for h in range(m-j+1):
            F[j+h] += v*b
            b = b*(D-2*j-h)//(h+1)
    return F

def examine(d, gaps):
    J = tuple(accumulate(gaps, initial=d))
    r = len(J)
    D = r*(r-1)//2 + sum(J)
    m = D//2
    g = interpolate([
        det([[paired(i+j, q) for j in J] for i in range(r)])
        for q in range(m+1)
    ])
    vand = prod(y-x for x, y in combinations(J, 2))
    assert g[0] == vand * prod(factorial(j) for j in J)
    assert sum(v << (D-2*j) for j, v in enumerate(g)) == det(
        [[(i+j+1)**(i+j) for j in J] for i in range(r)]
    )
    central = [v*comb(D-2*j, m-j) for j, v in enumerate(g)]
    N = -sum(v for v in central if v < 0)
    B = central[0]
    C = sum(central)
    zeros = 0
    if N >= B:
        F = half_coefficients(g, D)
        assert F[m] == C
        for k, v in enumerate(F):
            if v < 0:
                raw = interpolate([
                    det([[original(i+j, t) for j in J] for i in range(r)])
                    for t in range(D+1)
                ])
                assert raw[k] == raw[D-k] == v
                print("VERIFIED HIT:", "I", tuple(range(r)), "J", J,
                      "D", D, "k", k, "coefficient", v, flush=True)
                raise SystemExit
            if v == 0:
                zeros += 1 if 2*k == D else 2
    return Fraction(N, B), gaps, J, D, N, B, C, zeros

def insertions(gaps, v):
    return {gaps[:i] + (v,) + gaps[i:] for i in range(len(gaps)+1)}

initial = set()
for p, q in combinations(range(4), 2):
    for x, y in permutations(GAPS, 2):
        gaps = [1]*4
        gaps[p], gaps[q] = x, y
        initial.add(tuple(gaps))

parents = {}
totals = [0]*5
for r in range(5, 11):
    next_parents = {}
    rank_results = []
    for d in SHIFTS:
        if r == 5:
            families = {2: initial}
        else:
            families = {
                h: set().union(*(insertions(g, 1) for g in seeds))
                for (shift, h), seeds in parents.items() if shift == d
            }
            if r == 6:
                families[3] = set().union(*(
                    insertions(g, v) for g in parents[d, 2]
                    for v in GAPS if v not in g
                ))
        for h, shapes in sorted(families.items()):
            results = sorted((examine(d, g) for g in sorted(shapes)),
                             key=lambda e: (-e[0], e[1]))
            next_parents[d, h] = [e[1] for e in results[:2]]
            rank_results.extend(results)
            R, _, J, D, N, B, C, _ = results[0]
            direct = sum(e[4] >= e[5] for e in results)
            print("rank/shift/exceptional", (r,d,h), "minors", len(results),
                  "direct", direct, "max floor(1e6*N/B)", 10**6*N//B,
                  "at J", J, flush=True)
    parents = next_parents
    counts = [len(rank_results), sum(e[3]+1 for e in rank_results),
              sum(e[4] > 0 for e in rank_results),
              sum(e[4] >= e[5] for e in rank_results),
              sum(e[7] for e in rank_results)]
    totals = [x+y for x, y in zip(totals, counts)]
    print("RANK TOTAL: minors, coefficients, N>0, direct, zero coefficients:",
          r, counts, flush=True)
    if r == 5:
        _, _, J, D, N, B, C, _ = max(rank_results, key=lambda e: e[0])
        print("Rank-5 maximum certificate: J,D,N,B,central coefficient",
              J, D, N, B, C, flush=True)
print("GRAND TOTAL: minors, coefficients, N>0, direct, zero coefficients:",
      totals, flush=True)
```
