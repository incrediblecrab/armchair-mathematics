```python
from collections import Counter
from itertools import combinations
from math import comb

# At X=z-1/(1-t), only hooks survive in the Hall-Littlewood P basis:
# after branching off z, the negative principal specialization kills noncolumns.
# Let G_s=(-1)^(n-s)[z^s]J_lambda[X]/(1-t)^n and
# D_h=C_(h,1^(n-h))/(t;t)_(n-h). The resulting triangular system is
# D_1=(1-t^n)G_0, D_(s+1)=G_s-D_s for s>=1.
# Solve from s=0 to a-1; the original strip sum uses only s=a,...,r.

def hooks(shape, k):
    return {
        (i, j): (k*(w-j) + L + 1, k*(w-j+1) + L)
        for i, w in enumerate(shape)
        for j in range(1, w+1)
        for L in [sum(v >= j for v in shape[i+1:])]
    }

def terms(r, k, low):
    lam = tuple(range(r, 0, -1))
    n, a = sum(lam), r-3
    H = hooks(lam, k)
    for s in (range(a) if low else range(a, r+1)):
        for chosen in combinations(range(r), s):
            R = set(chosen)
            C = {lam[i] for i in R}
            eta = tuple(w - (i in R) for i, w in enumerate(lam))
            E = hooks(eta, k)
            f = Counter(range(1, n-a+1))
            f[1] -= n
            if low:
                # c_lambda/c_eta, then the separate monic branching factor
                # prod_{R\C} b_eta(x)/b_lambda(x), b=c/c'.
                f.update(h for h, hp in H.values())
                f.subtract(h for h, hp in E.values())
                for x, (h, hp) in E.items():
                    if x[0] in R and x[1] not in C:
                        g, gp = H[x]
                        f.update((h, gp))
                        f.subtract((hp, g))
                if s == 0:
                    f[n] += 1
                sign = (-1)**(a-1-s)
            else:
                for cells, delta in ((H, 1), (E, -1)):
                    for (i, j), (h, hp) in cells.items():
                        f[hp if i in R and j not in C else h] += delta
                sign = (-1)**(s-a)
            yield sign, k*sum(comb(w, 2) for w in eta), f

def mul(p, h):
    b = p + [0]*h
    for i, v in enumerate(p, h):
        b[i] -= v
    return b

def exact_sum(ts):
    ts = list(ts)
    keys = sorted(set().union(*(f.keys() for _, _, f in ts)))
    base = {h:min(f[h] for _, _, f in ts) for h in keys}
    total = []
    for sign, shift, f in ts:
        p = [sign]
        for h in keys:
            for _ in range(f[h]-base[h]):
                p = mul(p, h)
        total.extend([0]*max(0, shift+len(p)-len(total)))
        for d, v in enumerate(p, shift):
            total[d] += v
    while total and total[-1] == 0:
        total.pop()
    assert total
    for h, m in base.items():
        for _ in range(max(m, 0)):
            total = mul(total, h)
    for h, m in base.items():
        for _ in range(max(-m, 0)):
            assert len(total) > h
            for i in range(h, len(total)):
                total[i] += total[i-h]
            assert not any(total[-h:]), ("inexact division", h)
            del total[-h:]
    return total

count = 0
for r in range(6, 10):
    for k in (2, 3, 7, 13):
        short = exact_sum(terms(r, k, True))
        long = exact_sum(terms(r, k, False))
        assert short == long, (r, k, "triangular inversion mismatch")
        lo = next(i for i, v in enumerate(short) if v)
        hi = len(short)-1
        assert min(short[lo:]) == short[lo] == short[hi] == 1
        count += hi-lo+1
        print("r,k", (r,k), "identical full polynomials; positive support",
              (lo,hi), flush=True)
print("Strictly positive coefficients verified by both sums:", count)
```
