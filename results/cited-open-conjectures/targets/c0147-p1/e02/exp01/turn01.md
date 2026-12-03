```python
from collections import Counter
from itertools import permutations

def cells(shape):
    for i, width in enumerate(shape):
        for j in range(1, width + 1):
            yield i, j, width - j, sum(w >= j for w in shape[i+1:])

def strip(upper, lower):
    # Exponents of q-integers in the horizontal-strip weight (22), t=q^2.
    e = Counter()
    for i, j, a, leg in cells(lower):
        if upper[i] == lower[i] or sum(w >= j for w in upper[i+1:]) != leg:
            continue
        b = upper[i] - j
        e[a + 2*leg + 2] += 1
        e[b + 2*leg + 1] += 1
        e[a + 2*leg + 1] -= 1
        e[b + 2*leg + 2] -= 1
    return e

def expand(e):
    p = [1]
    for r, count in sorted(e.items()):
        assert count >= 0
        if r == 1:
            continue
        for _ in range(count):
            out, window = [], 0
            for i in range(len(p) + r - 1):
                if i < len(p):
                    window += p[i]
                if i >= r:
                    window -= p[i-r]
                out.append(window)
            p = out
    return p

def test(m):
    u, v = 3*m-2, 3*m-4
    mu = (u, v)
    lam = (3*m-3, 2*m-2, m-1)
    H = Counter(a + 2*(leg+1) for _, _, a, leg in cells(mu))
    terms = []

    # Extract x^(lambda+delta) after multiplying J/(1-q)^n by the alternant.
    delta = (2, 1, 0)
    for perm in permutations(range(3)):
        sign = (-1)**sum(perm[i] > perm[j] for i in range(3) for j in range(i+1, 3))
        a, b, c = (lam[i] + delta[i] - delta[perm[i]] for i in range(3))
        for x in range(v, u+1):
            y = a+b-x
            if not (x >= a >= y >= 0 and v >= y and u+v-x-y == c):
                continue
            mid = (x, y)
            e = H.copy()
            e.update(strip(mid, (a,)))
            e.update(strip(mu, mid))
            terms.append((sign, 0, e))

    # Construct the proposed product by omitting the designated cell itself.
    predicted = Counter()
    for i, j, a, leg in cells(mu):
        r = a + 1 + 2*leg
        if (i, j) == (0, v):
            assert (a, leg, r) == (2, 1, 5)
        else:
            predicted[r] += 1
    predicted.update((m, 3*m, 2, 2))
    terms.append((-1, m-1, predicted))

    # Clear all denominators and strip common factors before exact expansion.
    keys = sorted(set().union(*(e.keys() for _, _, e in terms)) - {1})
    common = {r: min(e[r] for _, _, e in terms) for r in keys}
    residual = []
    for sign, shift, e in terms:
        p = expand({r: e[r] - common[r] for r in keys})
        residual.extend([0] * max(0, shift + len(p) - len(residual)))
        for d, z in enumerate(p, shift):
            residual[d] += sign*z
    mismatch = next(((d, z) for d, z in enumerate(residual) if z), None)
    assert mismatch is None, (m, "first degree and actual-minus-predicted coefficient", mismatch)

    p = expand(predicted)
    assert min(p) == p[0] == p[-1] == 1 and p == p[::-1]
    return len(p), (m-1, m+len(p)-2), p[:3], p[len(p)//2]

total = 0
for m in range(4, 33):
    count, support, first, center = test(m)
    total += count
    if m in (4, 8, 16, 32):
        print("m =", m, "support =", support, "first three =", first)
    if m == 4:
        print("m = 4 central coefficient =", center)
print("29 whole-polynomial identities verified;", total, "strictly positive supported coefficients")
```
