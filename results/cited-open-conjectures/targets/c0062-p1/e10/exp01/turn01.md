```python
from collections import Counter
from itertools import permutations
from math import comb

# All series use the common denominator (1-t)^(4r-3).
# Return the numerator for the unnormalized HL Weyl sum, including t^(3r).
def weyl_num(alpha, mu, r):
    terms = Counter()
    for w in permutations(range(4)):
        v = tuple(alpha[i] for i in w)
        A, B, C = (sum(v[:j]) - sum(mu[:j]) for j in (1, 2, 3))
        if min(A, B, C) < 0:
            continue
        edges = ((0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3))
        inverted = [i for i, (a, b) in enumerate(edges) if w[a] > w[b]]
        for h14 in range(min(A, B, C) + 1):
            for h13 in range(min(A, B) - h14 + 1):
                for h24 in range(min(B-h14-h13, C-h14) + 1):
                    h = (A-h13-h14, h13, h14, B-h13-h14-h24, h24, C-h14-h24)
                    if any(h[i] for i in inverted):
                        continue
                    u = 3*r + len(inverted) - sum(h)
                    assert u >= 0
                    terms[u, sum(x > 0 for x in h)] += 1
    R = Counter()
    for (u, b), multiplicity in terms.items():
        # A noninverted edge of positive flow h contributes t^(-h)(1-t^2).
        for j in range(b + 1):
            R[u + 2*j] += multiplicity * (-1)**j * comb(b, j)
    return {i: c for i, c in R.items() if c}

def coeff(R, p, d):
    return sum(c * comb(d-i+p-1, p-1) for i, c in R.items() if i <= d)

def newton(values):
    out = []
    while values:
        out.append(values[0])
        values = [b-a for a, b in zip(values, values[1:])]
    return out

for r in range(4, 11):
    lam = (2*r+1, r+1, r-2, 0)
    mu = (r+1, r, r, r-1)
    p = 4*r-3
    R0 = weyl_num(lam, mu, r)
    # The hook derivative is -3t times its constant term:
    # each of the three arm-one boxes has leg zero.
    R1 = Counter({i+1: -3*c for i, c in R0.items()})
    for i in range(3):
        for j in range(i+1, 4):
            nu = list(lam)
            nu[i] -= 1
            nu[j] += 1
            assert nu == sorted(nu, reverse=True)
            # Down-Pieri weight is 1-t. The up-Pieri weight is [m_{nu_j}].
            # It cancels the Weyl stabilizer, including the repeated 1 at r=4.
            mult = Counter(nu)
            assert all(m == 1 for a, m in mult.items() if a != nu[j])
            for d, c in weyl_num(nu, mu, r).items():
                R1[d] += c
                R1[d+1] -= c
    R1 = {i: c for i, c in R1.items() if c}

    def H(s):
        return coeff(R0, p, 2*s+1) + coeff(R1, p, s)

    # For s >= S every numerator monomial is active, so H is a polynomial
    # of degree <= p-1. Its Newton differences certify the entire tail.
    S = max(max(R0)//2, max(R1))
    for attempt in range(8):
        dif = newton([H(S+i) for i in range(p+1)])
        assert dif[p] == 0
        if min(dif) >= 0 or H(S) < 0:
            break
        S *= 2
    prefix = [H(s) for s in range(S)]
    tail_degree = max((i for i, c in enumerate(dif) if c), default=-1)
    neg = next((s for s in range(S+p+1) if H(s) < 0), None)
    print("r", r, "H(0..3)", prefix[:4], "B1(0..3)",
          [coeff(R1, p, d) for d in range(4)],
          "prefix_min(s,value)", min(enumerate(prefix), key=lambda x: x[1]),
          "tail_start", S, "tail_degree", tail_degree,
          "positive_Newton_orders", [i for i, c in enumerate(dif) if c > 0],
          "negative_Newton_orders", [i for i, c in enumerate(dif) if c < 0],
          "highest_difference", dif[tail_degree], "negative_s", neg)
    if neg is not None:
        k = neg+1
        D = k*sum(comb(a, 2) for a in lam) + sum(i*a for i, a in enumerate(mu))
        print("candidate requiring direct conversion:", lam, mu, k, D-2*neg-1, H(neg))
```
