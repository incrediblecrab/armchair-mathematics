```python
from collections import Counter
from itertools import product, accumulate

def mul_binomial(p, h):
    a = p + [0] * h
    for i, v in enumerate(p):
        a[i + h] -= v
    return a

def div_binomial(p, h):
    # Divide in Z[t] by 1-t^h, checking the entire remainder.
    a = p.copy()
    for i in range(h, len(a)):
        a[i] += a[i-h]
    assert len(a) > h and not any(a[-h:]), ("inexact division", h)
    return a[:-h]

def heights(shape, width):
    return [0] + [sum(x >= j for x in shape) for j in range(1, width+1)]

def branch_factors(lam, eta, L, k):
    # Phi = (c_lam/c_eta) psi_lam/eta. On old cells in R\C
    # the b_eta/b_lam correction replaces both c-hooks by c'-hooks.
    E = heights(eta, lam[0])
    f = Counter()
    for i, row in enumerate(lam):
        for j in range(1, row+1):
            old = j <= eta[i]
            prime = old and eta[i] < row and E[j] == L[j]
            offset = (k-1) if prime else 0
            f[k*(row-j) + L[j]-i + offset] += 1
            if old:
                f[k*(eta[i]-j) + E[j]-i + offset] -= 1
    return {h: v for h, v in f.items() if v}

def unpack(x, w):
    # Recover signed coefficients; w is chosen from a rigorous l1 bound.
    B = 1 << w
    mask = B-1
    p = []
    while x:
        digit = x & mask
        if digit >= B//2:
            digit -= B
        p.append(digit)
        x = (x-digit) >> w
    return p or [0]

def qfactorial(n):
    p = [1]
    for j in range(1, n+1):
        p = list(accumulate(mul_binomial(p, j)))[:-1]
    return p

def scan(r, k):
    lam = tuple(range(2*r, 0, -2))
    n = sum(lam)
    L = heights(lam, lam[0])
    terms = []
    den = Counter()
    for eta in product(*(range(low, high+1)
                         for high, low in zip(lam, lam[1:] + (0,)))):
        removed = n-sum(eta)
        if not removed:
            continue
        shift = k*sum(x*(x-1)//2 for x in eta)
        f = branch_factors(lam, eta, L, k)
        assert sum(f.values()) == removed
        terms.append((removed, shift, f))
        for h, v in f.items():
            den[h] = max(den[h], -v)
    den = +den
    # After clearing the common denominator, a strip contributes at most
    # 2^(den.total()+removed) to the coefficient l1 norm.
    w = den.total() + lam[0] + len(terms).bit_length() + 2
    buckets = [0]*(lam[0]+1)
    for removed, shift, f in terms:
        a = 1
        for h in den.keys() | f.keys():
            multiplicity = den[h]+f.get(h, 0)
            assert multiplicity >= 0
            for _ in range(multiplicity):
                a -= a << (w*h)
        buckets[removed] += a << (w*shift)

    results = []
    for m in (1, r-1, r, r+1):
        b = n-m
        packed = sum((-1)**(s-m)*buckets[s] for s in range(m, lam[0]+1))
        p = unpack(packed, w)
        for h in range(1, b+1):
            p = mul_binomial(p, h)
        for h, mult in den.items():
            for _ in range(mult):
                p = div_binomial(p, h)
        for _ in range(n):
            p = div_binomial(p, 1)
        if m == 1:
            val = k*sum(x*(x-1)//2 for x in lam)
            assert p == [0]*val + qfactorial(n), ("column control", r, k)
            continue
        lo = next(i for i, v in enumerate(p) if v)
        hi = len(p)-1
        mid = (lo+hi)//2
        negative = [(i, v) for i, v in enumerate(p) if v < 0]
        print((r,m,k), "support hull", (lo,hi), "ends", (p[lo],p[hi]),
              "gaps", p[lo:].count(0), "negative count", len(negative),
              "first negative", negative[:1], flush=True)
        if (r,m,k) == (6,6,7):
            print("interior certificate", mid, p[mid], flush=True)
        results.append((len(negative), sum(v > 0 for v in p)))
    return results

results = [row for r in (4,5,6) for k in (2,4,7) for row in scan(r,k)]
print("entries, negative coefficients, positive coefficients, column controls:",
      len(results), sum(a for a,b in results), sum(b for a,b in results), 9)
```
