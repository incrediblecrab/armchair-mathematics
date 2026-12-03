```python
from collections import Counter
from functools import cache
from itertools import product

@cache
def cells(s):
    return tuple((i, j, w-1-j, sum(v > j for v in s[i+1:]))
                 for i, w in enumerate(s) for j in range(w))

@cache
def branches(s, maxrows):
    # Interlacing is equivalent to removing a horizontal strip.
    ranges = [range(s[i+1] if i+1 < len(s) else 0, w+1)
              for i, w in enumerate(s)]
    return tuple(tuple(x for x in b if x) for b in product(*ranges)
                 if not any(b[maxrows:]))

def compact(counts):
    return tuple(sorted((h, e) for h, e in counts.items() if e))

@cache
def psi(s, b):
    # P-branching: product of b_inner(c)/b_outer(c) over R minus C.
    pad = b + (0,)*(len(s)-len(b))
    newcols = {j for i, w in enumerate(s) for j in range(pad[i], w)}
    f = Counter()
    for i, j, arm, leg in cells(b):
        if pad[i] == s[i] or j in newcols:
            continue
        old = 3*arm + leg
        new = old + 3*(s[i]-pad[i])  # column j did not change
        for h, e in ((old+1, 1), (old+3, -1), (new+3, 1), (new+1, -1)):
            f[h] += e
    return compact(f)

def run(a):
    s = (a, 4, 3, 2, 1)
    n = sum(s)
    H = 2*n + sum(3*arm+leg for _, _, arm, leg in cells(s))
    D = H + 3
    one = [1] + [0]*D

    def apply(v, factors, shift=0):
        # Exact in Z[q]/q^(D+1); all denominator factors have constant 1.
        m = D+1-shift
        if m <= 0:
            return [0]*(D+1)
        p = v[:m]
        for h, e in factors:
            assert h > 0
            if e > 0:
                for _ in range(e):
                    for d in range(m-1, h-1, -1):
                        p[d] -= p[d-h]
            else:
                for _ in range(-e):
                    for d in range(h, m):
                        p[d] += p[d-h]
        return [0]*shift + p

    f = Counter(3*arm+leg+1 for _, _, arm, leg in cells(s))
    f[1] -= n
    states = {s: apply(one, compact(f))}
    # Remove y*q^2, y*q, y. Their total y-degree telescopes to n-|b|.
    for power in (2, 1, 0):
        nxt = {}
        for outer, v in states.items():
            for b in branches(outer, 3+power):
                term = apply(v, psi(outer, b), power*(sum(outer)-sum(b)))
                if b in nxt:
                    nxt[b] = [x+y for x, y in zip(nxt[b], term)]
                else:
                    nxt[b] = term
        states = nxt

    F = [[0]*(D+1) for _ in range(n+1)]
    for b, v in states.items():
        # Principal specialization of P_b(1,q,q^2; q^3,q).
        f = Counter()
        for i, j, arm, leg in cells(b):
            f[3*j+3-i] += 1
            f[3*arm+leg+1] -= 1
        term = apply(v, compact(f), sum(i*w for i, w in enumerate(b)))
        r = n-sum(b)
        F[r] = [x+y for x, y in zip(F[r], term)]

    # At y=q^3 the entire result is the six-letter principal specialization.
    f = Counter(3*j+6-i for i, j, _, _ in cells(s))
    f[1] -= n
    six = apply(one, compact(f), sum(i*w for i, w in enumerate(s)))
    assert all(six[d] == sum(F[r][d-3*r] for r in range(min(n,d//3)+1))
               for d in range(D+1))
    assert F == F[::-1]
    assert all(v[:H+1] == v[:H+1][::-1] and not any(v[H+1:]) for v in F)

    print("a,n,H =", a, n, H, flush=True)
    for r in range(n//2-2, n//2+1):
        p = [F[r][d]-F[r-1][d] for d in range(H+1)]
        nz = [d for d, c in enumerate(p) if c]
        neg = [(d, F[r-1][d], F[r][d], p[d]) for d in nz if p[d] < 0]
        lo, hi = min(nz), max(nz)
        print("r", r, "support endpoints", (lo,hi),
              "interior zeros", [d for d in range(lo,hi+1) if p[d] == 0],
              "endpoint value", p[lo], "minimum on support", min(p[d] for d in nz),
              "d=7,8,9", p[7:10], "center (previous,current,difference)",
              (F[r-1][H//2], F[r][H//2], p[H//2]),
              "negative hits (d,previous,current,difference)", neg, flush=True)

for a in (6, 8, 10):
    run(a)
```
