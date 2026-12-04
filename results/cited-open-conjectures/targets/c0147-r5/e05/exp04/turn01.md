```python
from collections import Counter, defaultdict
from fractions import Fraction
from functools import cache
from itertools import product
from math import prod

def test(mu, k, targets):
    n = sum(mu)
    top = tuple(sum(w > j for w in mu) for j in range(mu[0]))
    needed = {b for a in targets for b in (a - 1, a)}
    D = sum(w - j - 1 + k * (1 + sum(v > j for v in mu[i+1:])) - 1
            for i, w in enumerate(mu) for j in range(w))

    # b_v(c) = (1-q^u)/(1-q^v) at Macdonald parameters (q^k,q).
    @cache
    def hooks(h):
        out = {}
        for i, w in enumerate(h):
            for j in range(w):
                arm = w - j - 1
                leg = sum(v > j for v in h[i+1:])
                out[i, j] = (k*arm + leg + 1, k*(arm+1) + leg)
        return out

    @cache
    def strip(h, v):
        # P-branching factor psi_{h/v}: b_v/b_h on changed rows
        # outside the columns of the added horizontal strip.
        padded = v + (0,) * (len(h) - len(v))
        cols = {j for w, u in zip(h, padded) for j in range(u, w)}
        f = Counter()
        for i, (w, u) in enumerate(zip(h, padded)):
            if w == u:
                continue
            for j in range(u):
                if j not in cols:
                    vn, vd = hooks(v)[i, j]
                    hn, hd = hooks(h)[i, j]
                    f.update((vn, hd))
                    f.subtract((vd, hn))
        return f

    base = Counter(u for u, _ in hooks(top).values())
    base[1] -= n
    terms = defaultdict(Counter)

    def visit(h, j, shift, f):
        if j < 0:
            b = n - sum(h)
            if b not in needed:
                return
            # P_h(1,q,...,q^(k-1);q^k,q), by principal specialization.
            g = f.copy()
            g.update(k*(c+1) - i for i, w in enumerate(h) for c in range(w))
            g.subtract(u for u, _ in hooks(h).values())
            shift += sum(i*w for i, w in enumerate(h))
            assert sum(g.values()) == 0
            key = tuple(sorted((e, m) for e, m in g.items() if m))
            terms[b, key][shift] += 1
            return
        lower = h[1:] + (0,) if h else ()
        for rows in product(*(range(lo, hi+1) for lo, hi in zip(lower, h))):
            v = tuple(x for x in rows if x)
            if len(v) > k+j or sum(v[:k]) < n-max(targets):
                continue
            g = f.copy()
            g.update(strip(h, v))
            visit(v, j-1, shift+j*(sum(h)-sum(v)), g)

    visit(top, k-1, 0, base)
    H = D + 3
    G = {b: [0]*(H+1) for b in needed}
    at2 = defaultdict(Fraction)
    for (b, factors), shifts in terms.items():
        p = [1] + [0]*H
        num = den = 1
        for e, m in factors:
            if m > 0:
                num *= (2**e-1)**m
                for _ in range(m):
                    for d in range(H, e-1, -1):
                        p[d] -= p[d-e]
            else:
                den *= (2**e-1)**(-m)
                for _ in range(-m):
                    for d in range(e, H+1):
                        p[d] += p[d-e]
        for s, count in shifts.items():
            at2[b] += Fraction((count << s)*num, den)
            for d in range(s, H+1):
                G[b][d] += count*p[d-s]

    for b in sorted(needed):
        v = G[b]
        assert not any(v[D+1:])
        assert v[:D+1] == v[:D+1][::-1]
        assert sum(c << d for d, c in enumerate(v)) == at2[b]

    print("mu", mu, "k", k, "D", D, "min_z", n-sum(top[:k]), flush=True)
    for a in targets:
        v = [x-y for x, y in zip(G[a][:D+1], G[a-1][:D+1])]
        nz = [d for d, c in enumerate(v) if c]
        neg = [(d, c) for d, c in enumerate(v) if c < 0]
        print(" a", a, "positive/zero/negative",
              (sum(c > 0 for c in v), v.count(0), len(neg)),
              "support", (nz[0], nz[-1]) if nz else None,
              "edge", v[nz[0]] if nz else 0, "middle", v[D//2],
              "nondecreasing_to_middle", all(v[i] <= v[i+1] for i in range(D//2)),
              "negative_witness", neg[:1], flush=True)
        if k == 2 and n == 16:
            print(" half", v[:D//2+1], flush=True)

test((4,3,3,3,2,1), 2, (6,7))
test((5,4,4,3,3,2,1), 3, (6,))
test((6,5,4,3,2,1), 3, (8,))
for r in range(4, 9):
    test((4,) + (3,)*r + (2,1), 2, (r+3, r+4))
```
