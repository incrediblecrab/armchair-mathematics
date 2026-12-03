```python
from math import cos, floor, pi, comb
from fractions import Fraction
from collections import Counter
import numpy as np
from sympy import primerange

D = 1 << 15

def cosine_floors(p):
    h = p // 2

    # Sign of D^h * (1 + sum_{j=1}^h 2*T_j(t/(2D))).
    # Its h distinct roots in t/D are precisely the required 2*cos values.
    def sign_at(t):
        prev, cur, acc = 2, t, 1
        for _ in range(h):
            acc = D * acc + cur
            prev, cur = cur, t * cur - D * D * prev
        return (acc > 0) - (acc < 0)

    f = [floor(D * 2 * cos(2 * pi * r / p)) for r in range(1, h + 1)]
    assert all(x > y for x, y in zip(f, f[1:]))
    assert all(sign_at(x) * sign_at(x + 1) == -1 for x in f)
    return [2 * D] + f

def clique_number(p, a, S, prefix):
    twice = S | (S << p)

    def exists(k):
        # Rotate a smallest cyclic gap g to the initial edge (0,g).
        gaps = S & prefix[p // k + 1]
        while gaps:
            bit = gaps & -gaps
            gaps ^= bit
            g = bit.bit_length() - 1

            def extend(last, rem, common):
                lo, hi = last + g, p - rem * g
                if lo > hi:
                    return False
                choices = common & (prefix[hi + 1] ^ prefix[lo])
                if rem == 1:
                    return bool(choices)
                while choices:
                    vb = choices & -choices
                    choices ^= vb
                    v = vb.bit_length() - 1
                    if extend(v, rem - 1, common & (twice >> (p - v))):
                        return True
                return False

            if extend(g, k - 2, S & (twice >> (p - g))):
                return True
        return False

    for k in range(3, p // a + 1):
        if not exists(k):
            return k - 1
    return p // a

def update(table, key, num, den, obj):
    old = table.get(key)
    if old is None or num * old[1] > old[0] * den:
        table[key] = (num, den, obj)

counts = Counter()
best_lo, best_hi = {}, {}
unresolved, hits = [], []
for p in map(int, primerange(7, 84)):
    h, first = p // 2, p // 8 + 1
    f = cosine_floors(p)
    pref = np.zeros((h + 1, h), dtype=np.int64)
    for r in range(1, h + 1):
        pref[r] = pref[r - 1] + [f[min(j*r % p, -j*r % p)] for j in range(1, h + 1)]
    prefix = [(1 << i) - 1 for i in range(p + 1)]
    bands = {(i, j): (prefix[j+1] ^ prefix[i]) | (prefix[p-i+1] ^ prefix[p-j])
             for i in range(first, h+1) for j in range(i, h+1)}
    local = Counter()
    local_best = {}
    for a in range(first, h - 1):
        params = [(b, c, d) for b in range(a, h-1)
                  for c in range(b+2, h+1) for d in range(c, h+1)]
        B, C, E = np.array(params, dtype=np.int64).T
        widths = B - a + E - C + 2
        L = pref[B] - pref[a-1] + pref[E] - pref[C-1]
        U = L + widths[:, None]
        base = (2 * widths * D)**2
        slo = base + 2 * (np.maximum(L, 0)**2).sum(axis=1)
        shi = base + 2 * (np.maximum(U, 0)**2).sum(axis=1)
        for (b, c, d), l, u in zip(params, slo.tolist(), shi.tolist()):
            S = bands[a, b] | bands[c, d]
            w = clique_number(p, a, S, prefix)
            obj = (p, a, b, c, d, w)
            local[w] += 1
            den = (D * p * (w-1))**2
            nl, nu = l*w*w, u*w*w
            update(best_lo, w, nl, den, obj)
            update(best_hi, w, nu, den, obj)
            update(local_best, w, nu, den, obj)
            if nl > den:
                hits.append((obj, l, u, D*D))
            elif nu > den:
                unresolved.append((obj, l, u, D*D))
    assert local.total() == comb(h-first+2, 4)
    counts.update(local)
    rec = local_best.get(3)
    print("p", p, "count", local.total(), "omega3", local[3],
          "max omega3 squared ratio upper",
          None if rec is None else round(rec[0]/rec[1], 8), flush=True)

print("TOTAL", counts.total(), "by omega", sorted(counts.items()))
print("Squared ratio = s+ / [p(1-1/omega)]^2. Exact enclosures for its class maxima:")
for w in sorted(counts):
    ln, ld, lo_obj = best_lo[w]
    un, ud, hi_obj = best_hi[w]
    print(w, Fraction(ln, ld), Fraction(un, ud), "lower/upper witnesses", lo_obj, hi_obj)
print("certified hits", len(hits), hits[:10], "unresolved", len(unresolved), unresolved[:10])
```
