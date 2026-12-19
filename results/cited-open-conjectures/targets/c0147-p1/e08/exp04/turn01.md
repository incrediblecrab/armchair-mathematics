```python
from functools import cache
from itertools import combinations
from collections import Counter

def mul(a, b, R):
    out = [0] * (R + 1)
    for i, x in enumerate(a):
        if x:
            for j in range(min(len(b), R + 1 - i)):
                out[i + j] += x * b[j]
    return out

@cache
def columns(h, k, R):
    base = sum(i // 3 for i in range(h))
    out = []
    for p in combinations(range(3 * k), h):
        e = sum(i // 3 for i in p) - base
        if e <= R:
            out.append((e, p, sum(i % 3 == 0 for i in p),
                        sum(i % 3 == 1 for i in p)))
    return sorted(out)

def schur_weights(lam, mu, k, R):
    # Column-by-column SSYT enumeration, with q degree measured above minimum.
    n = sum(lam)
    hs = [sum(x >= j for x in lam) for j in range(1, lam[0] + 1)]
    bound = [1] + [0] * R
    for h in hs:
        counts = Counter(e for e, p, a, b in columns(h, k, R))
        bound = mul(bound, [counts[i] for i in range(R + 1)], R)
    # Pack y1^a y2^b y3^(size-a-b) at digit a+(n+1)b. Ignoring
    # row constraints bounds every digit, including all intermediate sums.
    width = max(1, (sum(bound).bit_length() + 7) // 8)
    old = [(0, (), [1])]
    for j, h in enumerate(hs):
        copies = 1
        while j + copies < len(hs) and hs[j + copies] == h:
            copies += 1
        new = []
        for e, p, a, b in columns(h, k, R):
            # Each later equal-height column has excess at least e.
            lim = R - copies * e
            if lim < 0:
                break
            v = [0] * (lim + 1)
            for low, prev, w in old:
                if low > lim:
                    break
                if any(x > y for x, y in zip(prev, p)):
                    continue
                for i in range(min(len(w), lim - low + 1)):
                    v[low + i] += w[i]
            low = next((i for i, x in enumerate(v) if x), None)
            if low is not None:
                shift = 8 * width * (a + (n + 1) * b)
                new.append((e + low, p, [x << shift for x in v[low:]]))
        old = sorted(new, key=lambda x: x[0])
    packed = [0] * (R + 1)
    for low, p, w in old:
        for i, x in enumerate(w):
            packed[low + i] += x
    raw = [x.to_bytes((x.bit_length() + 7) // 8, "little") for x in packed]
    def digit(a, b):
        start = width * (a + (n + 1) * b)
        return [int.from_bytes(s[start:start + width], "little") for s in raw]
    result = {}
    for a in range(n, mu[0] - 1, -1):
        for b in range(min(a, n - a), -1, -1):
            c = n - a - b
            if 0 <= c <= min(b, mu[2]):
                w = digit(a, b)
                assert w == digit(c, a)
                result[a, b, c] = w
    return result

@cache
def psi(top, bot, k, R):
    # Horizontal-strip weight (22) of the second paper.
    powers = Counter()
    for r, u in enumerate(bot):
        if u == top[r]:
            continue
        for j in range(1, u + 1):
            leg = sum(z >= j for z in bot[r + 1:])
            if sum(z >= j for z in top[r + 1:]) != leg:
                continue
            a, A = u - j, top[r] - j
            powers[a + k * (leg + 1)] += 1
            powers[A + 1 + k * leg] += 1
            powers[a + 1 + k * leg] -= 1
            powers[A + k * (leg + 1)] -= 1
    v = [1] + [0] * R
    for s, power in powers.items():
        if s > R:
            continue
        assert s > 0
        for _ in range(max(0, power)):
            for i in range(R, s - 1, -1):
                v[i] -= v[i - s]
        for _ in range(max(0, -power)):
            for i in range(s, R + 1):
                v[i] += v[i - s]
    return tuple(v)

@cache
def pweight(top, wt, k, R):
    # The first and second subshapes have sizes a and a+b.
    a, b, c = wt
    v = [0] * (R + 1)
    for u in range(max(top[1], a, a + b - top[1]),
                   min(top[0], a + b - top[2]) + 1):
        mid = (u, a + b - u, 0)
        w = mul(psi(top, mid, k, R), psi(mid, (a, 0, 0), k, R), R)
        for i, x in enumerate(w):
            v[i] += x
    return tuple(v)

def scan(lam, mu, k, R, expected_minimum):
    f = schur_weights(lam, mu, k, R)
    keys = sorted(f, reverse=True)
    leading = []
    for j, top in enumerate(keys):
        v = f[top]
        if v[0]:
            leading.append((top, v[0]))
        if top == mu:
            break
        if not any(v):
            continue
        for wt in keys[j + 1:]:
            if wt[0] > top[0] or wt[2] < top[2]:
                continue
            # Remove common full columns in rank three, Eq. (77).
            s = top[2]
            w = pweight(tuple(x - s for x in top),
                        tuple(x - s for x in wt), k, R)
            corr = mul(v, w, R)
            for i, x in enumerate(corr):
                f[wt][i] -= x
    assert leading == expected_minimum, (lam, mu, k, leading)
    v = f[mu]
    # H_k = c'_mu/(1-q)^n, from Macdonald Cauchy projection.
    for r, row in enumerate(mu):
        for j in range(1, row + 1):
            h = row - j + 1 + k * sum(z >= j for z in mu[r + 1:])
            v = mul(v, [1] * min(h, R + 1), R)
    return tuple(v)

for family in ("control", "primary"):
    signs = Counter()
    for m in (range(4, 10) if family == "control" else range(5, 13)):
        if family == "control":
            lam, mu = (m + 1, m, m, m - 1), (2*m - 2, m + 1, m + 1)
            ks, R = (2, 3), 9
            expect = [((2*m, m, m), 1), ((2*m - 1, m + 1, m), 1)]
        else:
            lam, mu = (m, m, m, m - 1, m - 2), (2*m - 2, 2*m - 3, m + 2)
            ks, R = range(2, 9), 6
            expect = [((2*m - 1, 2*m - 2, m), 1)]
        L = sum(x * (i // 3) for i, x in enumerate(lam))
        for k in ks:
            v = scan(lam, mu, k, R, expect)
            print(family, "m,k,L =", (m, k, L), v, flush=True)
            signs.update((x > 0) - (x < 0) for x in v)
            if family == "control":
                assert v[m - L] == k - 2, (m, k, v)
    print(family, "counts by sign:", dict(signs), flush=True)
```
