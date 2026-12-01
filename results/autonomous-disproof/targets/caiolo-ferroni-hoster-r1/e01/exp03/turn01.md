```python
from math import comb, prod
from itertools import permutations

def gamma(q, n):
    C = [[1]]
    for m in range(1, 8):
        prev = C[-1]
        C.append([1] + [prev[a-1] + q**a * prev[a] for a in range(1, m)] + [1])

    # H[(i,j)] is the dual Chow polynomial from a fixed flat to the top.
    H = {(7, 2): [1]}
    for i in range(7, -1, -1):
        for j in range(2, -1, -1):
            if (i, j) == (7, 2):
                continue
            h = [0] * (9-i-j)
            for k in range(i, 8):
                for l in range(j, 3):
                    if (k, l) == (i, j):
                        continue
                    a, b = k-i, l-j
                    count = C[7-i][a] * (n if (j, l) == (0, 1) else 1)
                    # Sign-twisted reverse characteristic kernel is prod(c*x-1).
                    factors = [q**e for e in range(a)]
                    if b:
                        factors.append(1)
                    if b == 2:
                        factors.append(n-1)
                    factors.remove(1)  # divide by x-1, Definition 2.4
                    p = H[k, l][:]
                    for c in factors:
                        p = [c*s-t for s, t in zip([0]+p, p+[0])]
                    for e, v in enumerate(p):
                        h[e] += count*v
            H[i, j] = h

    h = H[0, 0]
    assert h == h[::-1] and h[0] == q**21*(n-1)
    rem, g = h[:], []
    for i in range(5):
        g.append(rem[i])
        for j in range(9-2*i):
            rem[i+j] -= g[i]*comb(8-2*i, j)
    assert not any(rem)
    return g

perms = {}
for k in (2, 3, 4):
    perms[k] = [
        ((-1)**sum(p[i] > p[j] for i in range(k) for j in range(i+1, k)),
         tuple(i+p[i] for i in range(k)))
        for p in permutations(range(k))
    ]

def hermite(g):
    e, d, c, b, a = g
    # T[j] = a**j * s[j]: power sums of the roots of the monic
    # polynomial with coefficients 1, b, a*c, a**2*d, a**3*e.
    coeff = [1, b, a*c, a*a*d, a**3*e]
    T = [4]
    for j in range(1, 7):
        T.append(-sum(coeff[i]*T[j-i] for i in range(1, min(5, j)))
                 - (j*coeff[j] if j <= 4 else 0))
    return [sum(sign*prod(T[t] for t in indices) for sign, indices in perms[k])
            for k in (2, 3, 4)]

def powers(values):
    # Recover ordinary monomial coefficients from values at 0,1,...,D.
    # All polynomials interpolated here have integer coefficients.
    row, newton, fac = list(values), [], 1
    while row:
        v, r = divmod(row[0], fac)
        assert r == 0
        newton.append(v)
        fac *= len(newton)
        row = [y-x for x, y in zip(row, row[1:])]
    p = []
    for i in reversed(range(len(newton))):
        p = [x-i*y for x, y in zip([0]+p, p+[0])]
        p[0] += newton[i]
    return p

# Symbolic certificate on the whole quadrant q=2+u, n=3+v.
# Each gamma coefficient has bidegree <= (21,1): a projective
# jump of size a contributes at most a*(7-k)+binom(a,2) to q-degree,
# and the uniform coordinate can either enter an atom or jump 0->2 once.
# The kth scaled Hermite determinant is homogeneous of degree k*(k-1)
# in gamma, since entry (i,j) has homogeneous degree i+j.
names = ["g0", "g1", "g2", "g3", "g4", "D2", "D3", "D4"]
weights = [1]*5 + [2, 6, 12]
grids = [[] for _ in names]
for q in range(2, 2+21*12+1):
    g3, g4 = gamma(q, 3), gamma(q, 4)
    slope = [b-a for a, b in zip(g3, g4)]
    if q in (2, 7, 251):
        assert gamma(q, 19) == [a+16*b for a, b in zip(g3, slope)]
    samples = []
    for v in range(13):
        g = [a+v*b for a, b in zip(g3, slope)]
        samples.append(g + hermite(g))
    if q == 2:
        print("q=2,n=3: gamma and scaled leading minors =", samples[0], flush=True)
    for idx, w in enumerate(weights):
        if q-2 <= 21*w:
            grids[idx].append(powers([s[idx] for s in samples[:w+1]]))

for name, w, grid in zip(names, weights, grids):
    columns = [powers(col) for col in zip(*grid)]
    terms = {(i,j): a for j, col in enumerate(columns)
             for i, a in enumerate(col) if a}
    neg = [ij for ij, a in terms.items() if a < 0]
    print(name, "bidegree", (max(i for i,j in terms), max(j for i,j in terms)),
          "positive/negative coefficients", (len(terms)-len(neg), len(neg)),
          "constant", terms.get((0,0), 0), "first negative indices", neg[:6])
    if name.startswith("g"):
        print("  [q^21] at n=3, and its slope in n:",
              columns[0][21], columns[1][21])
```
