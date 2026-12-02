```python
from math import comb, gcd
from fractions import Fraction
from collections import Counter

def endpoint(r, relaxed):
    # h(F) = H*_{F,top}. Each extension is (rank, multiplicity, h).
    def flat(rk, extensions):
        d = r - rk
        a = [0] * d + [(-1)**d]
        for s, n, h in [(r, 1, (1,)), *extensions]:
            j = s - rk
            assert j > 0
            for i, v in enumerate(h):
                z = (-1)**(j + 1) * n * v
                for k in range(j + 1):
                    a[i + k] += z
        assert a.pop() == 0 and a == a[::-1]
        return a

    P, D = {}, {}  # partial transversals, unions of whole legs
    for i in range(r - 2, -1, -1):
        if i:
            D[i] = flat(i + 1, [
                (j + 1, comb(r - i, j - i), D[j])
                for j in range(i + 1, r - 1)
            ])
        ext = [(j, comb(r - i, j - i) * 2**(j - i), P[j])
               for j in range(i + 1, r - 1)]
        ext += [(j + 1, comb(r - i, j - i), D[j])
                for j in range(max(1, i), r - 1)]
        # Each intact odd transversal above P_i is one coatom;
        # after relaxation, exactly r-i of its replacements contain P_i.
        ext.append((r - 1, 2**(r - i - 1) * ((r - i) if relaxed else 1), (1,)))
        P[i] = flat(i, ext)

    a = P[0][:]
    d = r - 1
    gamma = []
    for i in range(d // 2 + 1):
        g = a[i]
        gamma.append(g)
        for k in range(d - 2*i + 1):
            a[i + k] -= g * comb(d - 2*i, k)
    assert not any(a)
    return gamma

def flag_slope(r):
    # Independent per-relaxation computation using Theorem 4.9.
    N = 1 << (r - 1)
    f = [0] * N
    for mask in range(N // 2, N):
        last, chains = 0, 1
        for j in range(1, r - 1):
            if mask & (1 << (j - 1)):
                chains *= comb(r - last, j - last)
                last = j
        f[mask] = chains * (r - last - 1)
    for i in range(r - 1):
        bit = 1 << i
        for mask in range(N):
            if mask & bit:
                f[mask] -= f[mask ^ bit]
    g = [0] * ((r - 1)//2 + 1)
    for S in range(N // 2):
        if not (S & (S << 1)):
            g[S.bit_count()] += f[(N - 1) ^ S]
    return g

def primitive(a):
    g = gcd(*a)
    return [v // g for v in a] if g > 1 else a

def negative_remainder(a, b):
    # Divisor sign does not change the remainder. Positive scaling
    # throughout preserves the signs of the rational Sturm chain.
    b = b if b[-1] > 0 else [-v for v in b]
    a = list(a)
    while len(a) >= len(b):
        shift, lead = len(a) - len(b), a[-1]
        a = [b[-1] * v for v in a]
        for j, v in enumerate(b):
            a[shift + j] -= lead * v
        while a and not a[-1]:
            a.pop()
        a = primitive(a)
    return [-v for v in a]

def variations(values):
    signs = [v > 0 for v in values if v]
    return sum(a != b for a, b in zip(signs, signs[1:]))

def sturm_negative(g):
    assert g[0] > 0 and g[-1] > 0
    seq = [primitive(g), primitive([i*g[i] for i in range(1, len(g))])]
    while len(seq[-1]) > 1:
        rem = negative_remainder(seq[-2], seq[-1])
        if not rem:
            break
        seq.append(rem)
    left = variations([p[-1] * (-1)**(len(p)-1) for p in seq])
    right = variations([p[0] for p in seq])
    return left - right

def eval_scaled(g, t):
    n, d = t.numerator, t.denominator
    return sum(a * n**i * d**(len(g)-1-i) for i, a in enumerate(g))

def separators(a, b):
    for res in (1, 4, 16, 64, 256):
        magnitudes = sorted({Fraction(k, res) * Fraction(2)**e
                             for e in range(-32, 24)
                             for k in range(res, 2*res)})
        groups = []
        for u in magnitudes:
            t = -u
            v, w = eval_scaled(a, t), eval_scaled(b, t)
            if v*w <= 0:
                continue
            sign = 1 if v > 0 else -1
            if not groups or groups[-1][0] != sign:
                groups.append((sign, []))
            groups[-1][1].append(t)
        if len(groups) == len(a) and groups[0][0] == 1:
            return [str(min(ts, key=lambda t: abs(t.numerator) + t.denominator))
                    for _, ts in groups]
    return None

total = 0
for r in range(7, 15):
    m, q = 2**(r - 1), (r - 1)//2
    a, b, slope = endpoint(r, False), endpoint(r, True), flag_slope(r)
    assert all(v + m*s == w for v, s, w in zip(a, slope, b))
    counts = Counter()
    for c in range(m + 1):
        g = [v + c*s for v, s in zip(a, slope)]
        k = sturm_negative(g)
        counts[k] += 1
        if k != q:
            import sympy as sp
            t = sp.Symbol("t")
            p = sp.Poly.from_list(g[::-1], t)
            factors = [(str(f.as_expr()), e, f.count_roots(-sp.oo, 0))
                       for f, e in p.sqf_list()[1]]
            if counts[k] == 1:
                print("exception: r,c,gamma,squarefree factors and counts",
                      r, c, g, factors, flush=True)
    total += m + 1
    print("r =", r, "gamma0 =", a, "per-relaxation slope =", slope)
    print("distinct negative gamma roots:case count =", dict(counts),
          "common sign points (+,-,... from right to left) =", separators(a, b),
          flush=True)
print("total integer cases =", total)
```
