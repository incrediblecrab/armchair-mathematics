```python
from itertools import combinations, permutations
from math import comb, factorial
from fractions import Fraction

def gaussians(q):
    B = [[1]]
    for j in range(1, 8):
        B.append([1] + [B[-1][b-1] + q**b * B[-1][b]
                        for b in range(1, j)] + [1])
    return B

def chow(n, q, B, direct=False):
    W = [(1,), (1, 1), (n-1, n, 1)]
    mob = [q**comb(j, 2) for j in range(8)]
    h = {}
    for i in range(3):
        for j in range(8):
            v = [0] * max(1, i+j)
            v[0] = int(i+j == 0) if direct else W[i][0] * mob[j]
            for a in range(i+1):
                for b in range(j+1):
                    d = i+j-a-b
                    if direct:
                        if not d:
                            continue
                        # Twisted reverse characteristic polynomial is prod(r*x-1).
                        roots = ([1, n-1] if i-a == 2 else [1]*(i-a))
                        roots += [q**k for k in range(j-b)]
                        roots.remove(1)  # divide by x-1
                        weight = [B[j][b] * (n if (i, a) == (2, 1) else 1)]
                        for r in roots:
                            weight = [u-vv for u, vv in
                                      zip([0]+[r*t for t in weight], weight+[0])]
                    else:
                        if d < 2:
                            continue
                        weight = [0] + [W[i][a]*B[j][b]*mob[j-b]]*(d-1)
                    for k, c in enumerate(h[a, b]):
                        for l, w in enumerate(weight):
                            v[k+l] += c*w
            h[i, j] = v
    return h[2, 7]

def gamma(h):
    v = h.copy()
    g = []
    for k in range(5):
        c = v[k]
        g.append(c)
        for j in range(9-2*k):
            v[k+j] -= c * comb(8-2*k, j)
    assert not any(v)
    return g

subsets = [I for k in range(1, 5) for I in combinations(range(4), k)]
terms = {}
for I in subsets:
    terms[I] = []
    for p in permutations(I):
        inv = sum(a > b for a, b in combinations(p, 2))
        terms[I].append(((-1)**inv, tuple(i+j for i, j in zip(I, p))))

def minors(g):
    # Congruence by diag(1,g0,g0^2,g0^3) clears Hermite denominators.
    c = [1] + [g[j]*g[0]**(j-1) for j in range(1, 5)]
    s = [4]
    for k in range(1, 7):
        s.append(-sum(c[j]*s[k-j] for j in range(1, min(k-1, 4)+1))
                 - (k*c[k] if k <= 4 else 0))
    out = {}
    for I in subsets:
        value = 0
        for sign, indices in terms[I]:
            term = sign
            for j in indices:
                term *= s[j]
            value += term
        out[I] = value
    return out

def differences(v):
    while v:
        yield v[0]
        v = [b-a for a, b in zip(v, v[1:])]

# Each gamma coefficient is affine in n and has q-degree <= binom(7,2).
# The scaled minor I is homogeneous of degree D=2*sum(I) in gamma.
# Recover it exactly in binom(n-3,a)*binom(q-2,b), not by extrapolation.
D = {I: 2*sum(I) for I in subsets}
table = {I: [[] for _ in range(D[I]+1)] for I in subsets}
slopes = []
for q in range(2, 2 + 21*max(D.values()) + 1):
    B = gaussians(q)
    h3 = chow(3, q, B)
    g3, g4 = gamma(h3), gamma(chow(4, q, B))
    step = [b-a for a, b in zip(g3, g4)]
    if q <= 23:
        slopes.append(step)
    if q == 2:
        assert h3 == chow(3, q, B, direct=True)
        print("n=3,q=2 H coefficients ascending:", h3)
        print("q=2 G coefficients at n=3, and increments per unit n:", g3, step)
    rows = []
    for t in range(1+max(D.values())):
        g = [a+t*b for a, b in zip(g3, step)]
        row = minors(g)
        for I, value in row.items():
            if value < 0:
                print("COUNTEREXAMPLE n,q,G,I,unscaled minor:",
                      3+t, q, g, I, Fraction(value, g[0]**D[I]))
                raise SystemExit
        rows.append(row)
    for I in subsets:
        d = D[I]
        if q <= 2+21*d:
            for a, v in enumerate(differences([row[I] for row in rows[:d+1]])):
                table[I][a].append(v)

print("Joint normalized limit G:",
      [Fraction(list(differences(list(col)))[21], factorial(21))
       for col in zip(*slopes)])
print("I | degrees in n,q | positive,negative Newton coefficients | sign at origin")
for I in subsets:
    pos = neg = dn = dq = 0
    first_negative = None
    for a, col in enumerate(table[I]):
        for b, v in enumerate(differences(col)):
            if v:
                dn, dq = max(dn, a), max(dq, b)
                pos += v > 0
                neg += v < 0
                if v < 0 and first_negative is None:
                    first_negative = (a, b)
    print(I, (dn, dq), (pos, neg), table[I][0][0] > 0,
          ("first negative at "+str(first_negative)) if neg else "")
```
