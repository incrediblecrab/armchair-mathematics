```python
from collections import Counter, defaultdict
from fractions import Fraction
from math import comb, prod

arcs = ((1, 7), (1, 6), (2, 6), (2, 5), (2, 4))
# Fan exponent order: (02,03,04,05,06). Boundary weights are 1.
steps = [
    [tuple(int(v == i) + int(v == j) - int(v == d) - int(v == d + 1)
           for v in range(2, 7)) for d in range(i, j)]
    for i, j in arcs
]

def multiply(P, terms):
    out = defaultdict(int)
    for a, b, c, d, e in terms:
        for (u, v, w, x, y), coeff in P.items():
            out[u+a, v+b, w+c, x+d, y+e] += coeff
    return out

stats = defaultdict(Counter)
best = {}
first_failure = None
binom = [tuple(comb(h, i) for i in range(h+1)) for h in range(13)]

def scan(P, m):
    global first_failure
    degree = sum(m)
    s = stats[degree]
    s["products"] += 1
    assert sum(P.values()) == prod((j-i)**r for (i, j), r in zip(arcs, m))
    slices = defaultdict(dict)
    for (a, q, c, d, e), coeff in P.items():
        if a < 0:
            slices[-a, c, d, e][q] = coeff

    for key, sl in slices.items():
        h = key[0]
        lo = min(sl)
        H = [sl.get(q, 0) for q in range(lo, max(sl)+1)]
        Q = H
        for _ in range(h):
            assert len(Q) >= 2, (m, key, lo, H)
            div = [Q[0]]
            for v in Q[1:-1]:
                div.append(v - div[-1])
            assert Q[-1] == div[-1], ("remainder", m, key, lo, H)
            Q = div
        back = [0] * len(H)
        for i, x in enumerate(Q):
            for j, b in enumerate(binom[h]):
                back[i+j] += x*b
        assert back == H and min(Q) >= 0 and Q[0] and Q[-1], (m, key, lo, H, Q)

        s["slices"] += 1
        s["max_width"] = max(s["max_width"], len(Q))
        gap = 0 in Q
        mode = Q.index(max(Q))
        nonuni = (any(Q[i] > Q[i+1] for i in range(mode)) or
                  any(Q[i] < Q[i+1] for i in range(mode, len(Q)-1)))
        s["gapped"] += gap
        s["nonunimodal"] += nonuni
        if (gap or nonuni) and first_failure is None:
            first_failure = (m, key, lo, H, Q)
        for i in range(1, len(Q)-1):
            num, den = Q[i]**2, Q[i-1]*Q[i+1]
            if num < den:
                s["negative_det"] += 1
                if first_failure is None:
                    first_failure = (m, key, lo, H, Q, lo+i, num-den)
            if den:
                s["positive_neighbor_tests"] += 1
                s["equalities"] += num == den
                old = best.get(degree)
                if old is None or num*old[1] < old[0]*den:
                    best[degree] = (num, den, (m, key, lo, H, Q, lo+i))

def visit(P, m, start):
    scan(P, m)
    if sum(m) == 12:
        return
    for i in range(start, 5):
        child = list(m)
        child[i] += 1
        visit(multiply(P, steps[i]), tuple(child), i)

P = {(0, 0, 0, 0, 0): 1}
for terms in steps:
    P = multiply(P, terms)
visit(P, (1, 1, 1, 1, 1), 0)

print("degree products slices max_width positive_neighbor_tests equalities negative_det gapped nonunimodal min_R")
for n in sorted(stats):
    s = stats[n]
    assert s["products"] == comb(n-1, 4)
    print(n, *(s[k] for k in ("products", "slices", "max_width", "positive_neighbor_tests",
                               "equalities", "negative_det", "gapped", "nonunimodal")),
          Fraction(*best[n][:2]) if n in best else "-")
print("Totals:", {k: sum(s[k] for s in stats.values()) for k in
                  ("products", "slices", "positive_neighbor_tests", "equalities",
                   "negative_det", "gapped", "nonunimodal")})
print("First failure:", first_failure)
if best:
    num, den, witness = min(best.values(), key=lambda row: Fraction(*row[:2]))
    print("Closest R:", Fraction(num, den))
    print("Multiplicity order (17,16,26,25,24); key (h,alpha04,alpha05,alpha06);"
          " lowest z exponent; H ascending; quotient ascending; center q:")
    print(witness)
```
