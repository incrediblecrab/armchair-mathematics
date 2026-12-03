```python
from fractions import Fraction
from math import comb, factorial
import numpy as np

expected = {
    13: (3560, Fraction(38647, 637408200)),
    14: (7504, Fraction(89, 3049800)),
    15: (15518, Fraction(1491197, 105867707400)),
    16: (31696, Fraction(1720463, 252453763800)),
}

def parts(m):
    return tuple(k for k in range(m.bit_length(), 0, -1) if m & (1 << (k-1)))

def test_width(w):
    N = 1 << w
    groups, targets, degrees = {}, [], []
    for m in range(1, N):
        lam = parts(m)
        corners = 0
        for r, k in enumerate(lam):
            if k > 1 and m & (1 << (k-2)):
                continue
            corners += 1
            pred = m - (1 if k == 1 else 1 << (k-2))
            src, dst = groups.setdefault((r, r+k-1), ([], []))
            src.append(pred)
            dst.append(m)
        if lam[0] == w and len(lam) >= 5 and corners >= 3:
            targets.append(m)
            degrees.append(sum(lam) - 2)
    assert len(targets) == expected[w][0]
    edges = [(np.array(src, dtype=np.intp), np.array(dst, dtype=np.intp))
             for _, (src, dst) in sorted(groups.items())]
    del groups
    idx = np.array(targets, dtype=np.intp)
    maxd = max(degrees)
    C = np.empty((len(targets), maxd+1), dtype=object)
    c = np.zeros(N, dtype=object)
    c[0] = 1  # Straight shapes, independently of the sweep starting at (2).
    for j in range(1, maxd+3):
        z = c.copy()
        for src, dst in edges:
            z[dst] += z[src]
        c = z - c
        if j >= 2:
            C[:, j-2] = c[idx]

    # Backward differencing twice sends binom(t,j) to binom(t-2,j-2).
    # Decode every monomial coefficient of d! Omega from its value at B=2^b.
    # The coefficient 1-norm of (t-2) falling k is (k+2)!/2, and
    # C_j <= j^(d+2) since a chain specifies a surjective labeling.
    params = {}
    for d in set(degrees):
        f = factorial(d)
        bound = f * comb(d+2, 2) * (d+1) * (d+2)**(d+2)
        b = bound.bit_length() + 1
        B = 1 << b
        ones = ((1 << (b*(d+1))) - 1) // (B-1)
        high = ones << (b-1)
        params[d] = (f, b, B, ones, high, [f // factorial(k) for k in range(d)])

    positive = zero = negative = ties = 0
    candidate = None
    low = expected[w][1]
    for i, (m, d) in enumerate(zip(targets, degrees)):
        f, b, B, ones, high, weights = params[d]
        a = C[i, :d+1].tolist()
        p = a[d]
        for k in range(d-1, -1, -1):
            p = (p << b) - (k+2)*p + weights[k]*a[k]
        assert p % B == 0  # Zero constant coefficient.
        biased = p + high
        npos = ((biased - ones) & high).bit_count()
        nneg = d+1 - (biased & high).bit_count()
        positive += npos
        negative += nneg
        zero += d - npos - nneg
        linear = ((biased >> b) & (B-1)) - B//2
        diff = linear*low.denominator - f*low.numerator
        assert diff >= 0
        ties += diff == 0
        if diff == 0:
            assert parts(m) == (*range(w, 4, -1), 3, 1)
            assert p % (B-1) == f  # Omega(1)=1.
        if nneg and candidate is None:
            for k in range(1, d+1):
                coef = ((biased >> (b*k)) & (B-1)) - B//2
                if coef < 0:
                    candidate = (parts(m), (2,), k, str(Fraction(coef, f)))
                    break
    assert ties == 1 and positive + zero + negative == sum(degrees)
    print("width", w, "shapes", len(targets), "nonconstant coefficients (+,0,-)",
          (positive, zero, negative), "minimum slope", low,
          "negative certificate", candidate, flush=True)
    return positive, zero, negative

results = [test_width(w) for w in expected]
print("total nonconstant coefficients (+,0,-)", tuple(map(sum, zip(*results))))
```
