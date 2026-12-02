```python
from math import comb, gcd
from time import monotonic
import sympy as sp

def primitive(a):
    g = gcd(*a)
    return [v // g for v in a] if g else []

def neg_remainder(a, b):
    # Positive scaling preserves the signs in the Sturm chain.
    if b[-1] < 0:
        b = [-v for v in b]
    a = a[:]
    while a and len(a) >= len(b):
        shift = len(a) - len(b)
        g = gcd(a[-1], b[-1])
        u, v = b[-1] // g, a[-1] // g
        a = [u * c for c in a]
        for j, c in enumerate(b):
            a[j + shift] -= v * c
        while a and a[-1] == 0:
            a.pop()
    return primitive([-c for c in a])

def variations(s):
    s = [v for v in s if v]
    return sum((a < 0) != (b < 0) for a, b in zip(s, s[1:]))

def sturm(g):
    a = primitive(g)
    b = primitive([i * a[i] for i in range(1, len(a))])
    chain = [a]
    while b:
        chain.append(b)
        a, b = b, neg_remainder(a, b)
    if len(chain[-1]) > 1:
        z = sp.Symbol("z")
        sf = sp.Poly.from_list(g[::-1], z, domain=sp.ZZ).sqf_part()
        return sturm([int(c) for c in reversed(sf.all_coeffs())])
    return (len(g) - 1,
            variations([p[-1] * (-1)**(len(p)-1) for p in chain]),
            variations([p[0] for p in chain]))

def experiment(q, maxrank, seconds):
    start = monotonic()
    H, K, row = [[1]], [None, [1]], [1]
    result = []
    for r in range(1, maxrank + 1):
        row = [1] + [row[j-1] + q**j * row[j] for j in range(1, r)] + [1]
        if r > 1:
            a, t = K[-1], q**(r-1)
            K.append([-a[0]] + [t*a[j-1] - a[j] for j in range(1, len(a))] + [t*a[-1]])
        # H = -(reduced dual kernel)^(-1), grouped by first subspace dimension.
        h = [0] * r
        for d in range(1, r + 1):
            for i, c in enumerate(K[d]):
                c *= row[d]
                for j, b in enumerate(H[r-d]):
                    h[i+j] += c*b
        H.append(h)
        assert h == h[::-1] and h[0] == q**comb(r, 2)
        if r < 5:
            continue
        rem, gamma = h[:], []
        for k in range((r-1)//2 + 1):
            c = rem[k]
            gamma.append(c)
            for j in range(r-2*k):
                rem[k+j] -= c * comb(r-1-2*k, j)
        assert not any(rem) and all(c > 0 for c in gamma)
        deg, left, right = sturm(gamma)
        result.append((r, deg, left, right))
        if r in (5, 7) and q == 2:
            print("sample q,r,gamma,Sturm:", q, r, gamma, (deg, left, right), flush=True)
        if left - right != deg:
            print("FAIL q,r:", q, r, "gamma ascending:", gamma,
                  "squarefree degree,V(-inf),V(0):", (deg, left, right), flush=True)
            return False
        if monotonic() - start > seconds:
            break
    print("q =", q, "consecutive ranks 5..", result[-1][0],
          "max squarefree Sturm deficit =", max(d-l+u for _, d, l, u in result),
          "all simple =", all(d == (r-1)//2 for r, d, _, _ in result),
          "last (rank,sf degree,V(-inf),V(0)) =", result[-1], flush=True)
    return True

for q, limit, seconds in [(2, 64, 105), (3, 38, 28), (4, 34, 22),
                          (5, 32, 19), (8, 30, 17), (9, 30, 17)]:
    if not experiment(q, limit, seconds):
        break
```
