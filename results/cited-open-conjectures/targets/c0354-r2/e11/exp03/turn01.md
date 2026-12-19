```python
from math import comb, erfc, exp, pi, sqrt

def tails(m, end):
    """Exact H(m,j) for floor(m/2) <= j <= end, by binomial symmetry."""
    s = m // 2
    b = comb(m, s)
    total = ((1 << m) - (b if m % 2 == 0 else 0)) // 2 + b
    H = {}
    for j in range(s, end + 1):
        H[j] = total
        total -= b
        b = b * (m - j) // (j + 1)
    return H

def best_product(n, t):
    # All admissible splits from (1.3); Pascal's rule advances H by two dimensions.
    V = {}
    total = b = 1
    for d in range(t, n - t + 1, 2):
        h = (d + t) // 2
        V[d] = total
        total = 4 * total + b * h // (d - h + 1) - b
        b = b * (d + 1) * (d + 2) // ((h + 1) * (d - h + 1))
    return max(v * V[n - d] for d, v in V.items())

def check_traces(r, H, product, delta):
    a, k = 4*r*r, 2*r*r
    m = a - r
    X = (1 << r) - 1
    Y = X << r
    full = X | Y
    anchors = 1 | (1 << r)
    W = full ^ anchors

    def C(E):
        return ((E & anchors) == anchors and bool(E & W)) or (
            (E & W) == W and bool(E & anchors))

    actual = base = 0
    rows, changes = [], set()
    for E in range(full + 1):
        i, j = (E & X).bit_count(), (E & Y).bit_count()
        e = int(C(E)) - int(C(full ^ E))
        e0 = (E & anchors).bit_count() - 1
        u, v = k + i - e, k + j - e
        rows.append((E, u, v))
        actual += H[u] * H[v]
        base += H[k + i - e0] * H[k + j - e0]
        if e != e0:
            changes.add(E)
    low = {1, 1 << r, anchors}
    assert changes == low | {full ^ E for E in low}
    assert base == product and actual == base + delta

    ones = zeros = 2*a
    for E, u, v in rows:
        for F, s, t in rows:
            neither, both = full ^ (E | F), E & F
            # Exact minima: in the constrained private block, two subsets
            # of sizes u,s can have intersection max(0,u+s-m).
            ones = min(ones, (neither & X).bit_count() + (both & Y).bit_count()
                       + max(0, u + s - m))
            zeros = min(zeros, (neither & Y).bit_count() + (both & X).bit_count()
                        + max(0, v + t - m))
    print("full trace check: r, ordered pairs, min common ones, min common zeros:",
          r, len(rows)**2, ones, zeros)
    assert ones == zeros == 2*r

parameters = list(range(2, 65)) + [96, 128, 256]
for r in parameters:
    a, k = 4*r*r, 2*r*r
    n, m = 2*a, a-r
    H = tails(m, k + r + 1)

    def D(x, y):
        return H[x] * H[y] - H[x+1] * H[y+1]

    # Order: first singleton, second singleton, anchor pair.
    losses = (D(k, k+1), D(k, k+1), D(k, k))
    gains = (D(k+r-2, k+r-1), D(k+r-2, k+r-1), D(k+r-1, k+r-1))
    delta = sum(gains) - sum(losses)
    assert all(g <= l for g, l in zip(gains, losses)) and gains[2] < losses[2]

    if r <= 24:
        product = tails(a, k+r)[k+r]**2
        assert product == best_product(n, 2*r)
        if r <= 5:
            check_traces(r, H, product, delta)
        if r <= 4:
            print("r, n, product, family, signed cardinality gain:",
                  r, n, product, product + delta, delta)
            print("  losses:", losses, "gains:", gains)
    if r in (2, 3, 4, 8, 16, 32, 64, 96, 128, 256):
        print(f"r={r}: r*2^(2r)*signed measure gain = {r*delta / (1 << (2*m)):.10f}")

def phiQ(z):
    return exp(-z*z/2) * erfc(z/sqrt(2)) / (2*sqrt(2*pi))

print("predicted scaled limit:", 6*(phiQ(1.5) - phiQ(0.5)))
print("strict integer deficit at all", len(parameters),
      "parameters; global product independently checked for r=2,...,24")
```
