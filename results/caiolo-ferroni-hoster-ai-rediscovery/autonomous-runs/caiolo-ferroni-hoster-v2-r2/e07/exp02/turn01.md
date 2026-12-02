```python
from math import comb, gcd
from fractions import Fraction
from collections import Counter

def incidence_sum(rank, lower, final=False):
    # For D=C^{-1}, use -C_gap; for H at the top, use A_gap-C_gap.
    out = [0] * (rank + 1 - int(final))
    for j, count, D in lower:
        gap = rank - j
        assert gap > 0
        weight = count if gap % 2 else -count
        for i, c in enumerate(D):
            for b in range(gap + 1 - int(final)):
                out[i + b] += weight * c
    return out

def spike(r):
    T, L = [[1]], {}
    for j in range(1, r - 1):
        T.append(incidence_sum(j, [(i, comb(j, i), T[i]) for i in range(j)]))
        lower = [(i, comb(j, i) * 2**i, T[i]) for i in range(j + 1)]
        lower += [(i + 1, comb(j, i), L[i]) for i in range(1, j)]
        L[j] = incidence_sum(j + 1, lower)

    def hyperplane(size):
        return incidence_sum(r - 1, [(i, comb(size, i), T[i]) for i in range(r - 1)])

    odd, new = hyperplane(r), hyperplane(r - 1)
    fixed = [(i, comb(r, i) * 2**i, T[i]) for i in range(r - 1)]
    fixed += [(j + 1, comb(r, j), L[j]) for j in range(1, r - 1)]

    def H(k):
        return incidence_sum(r, fixed + [
            (r - 1, 2**(r - 1) - k, odd), (r - 1, r * k, new)
        ], final=True)
    return H

def gamma(h):
    n, w, g = len(h) - 1, h.copy(), []
    for i in range(n // 2 + 1):
        c = w[i]
        g.append(c)
        for j in range(n - 2*i + 1):
            w[i + j] -= c * comb(n - 2*i, j)
    assert not any(w)
    return g

def primitive(p):
    while p and not p[-1]:
        p.pop()
    return [c // g for g in [gcd(*p)] for c in p] if p else []

def neg_rem(a, b):
    # Pseudo-division with positive scaling preserves Sturm signs.
    while len(a) >= len(b):
        shift = len(a) - len(b)
        m = a[-1] if b[-1] > 0 else -a[-1]
        a = [c * abs(b[-1]) for c in a]
        for j, c in enumerate(b):
            a[j + shift] -= m * c
        a = primitive(a)
    return [-c for c in a]

def chain(p):
    seq = [primitive(p.copy())]
    q = primitive([i*p[i] for i in range(1, len(p))])
    while q:
        seq.append(q)
        q = neg_rem(seq[-2], q)
    return seq

def variations(values):
    signs = [v > 0 for v in values if v]
    return sum(a != b for a, b in zip(signs, signs[1:]))

def sturm(p):
    p = primitive(p.copy())
    assert p and p[0] != 0
    seq = chain(p)
    if len(seq[-1]) > 1:
        from sympy import Poly, symbols
        t = symbols("t")
        sf = Poly(sum(c*t**i for i, c in enumerate(p)), t).sqf_part()
        seq = chain([int(c) for c in reversed(sf.all_coeffs())])
    minus_inf = variations(q[-1] * (-1)**(len(q)-1) for q in seq)
    zero = variations(q[0] for q in seq)
    return len(p)-1, len(seq[0])-1, minus_inf, zero

def sign_at(p, t):
    a, b = t.as_integer_ratio()
    v = sum(c * a**i * b**(len(p)-1-i) for i, c in enumerate(p))
    return (v > 0) - (v < 0)

def separators(p, q):
    d = len(p) - 1
    if min(p[0], q[0], p[-1], q[-1]) <= 0:
        return None
    for subdivisions in (1, 4, 16, 64):
        found, target = [], -1
        for e in range(-40, 41):
            for i in range(subdivisions):
                t = -Fraction(2)**e * Fraction(subdivisions+i, subdivisions)
                if sign_at(p, t) == sign_at(q, t) == target:
                    found.append(str(t))
                    target = -target
                    if len(found) == d - 1:
                        return found
    return None

total = deficits = 0
for r in range(7, 14):
    N, H = 2**(r-1), spike(r)
    g0, g1, gN = gamma(H(0)), gamma(H(1)), gamma(H(N))
    step = [b-a for a, b in zip(g0, g1)]
    assert gN == [a + N*b for a, b in zip(g0, step)]
    sep = separators(g0, gN)
    hist, hits = Counter(), 0
    for k in range(N + 1):
        g = [a + k*b for a, b in zip(g0, step)]
        result = sturm(g)
        hist[result] += 1
        degree, sf_degree, left, right = result
        if left - right != sf_degree:
            hits += 1
            if hits == 1:
                h = H(k)  # Recompute from actual surviving and new hyperplane counts.
                assert gamma(h) == g
                print("CANDIDATE r,k =", (r, k), "H ascending =", h,
                      "G ascending =", g, "H Sturm =", sturm(h), flush=True)
    total += N + 1
    deficits += hits
    print("r =", r, "G0 ascending =", g0, "G1-G0 =", step,
          "common separators (0 toward -infinity) =", sep,
          "histogram (degree,squarefree_degree,V(-inf),V(0)) =", dict(hist),
          "deficits =", hits, flush=True)
print("TOTAL =", total, "DEFICITS =", deficits)
```
