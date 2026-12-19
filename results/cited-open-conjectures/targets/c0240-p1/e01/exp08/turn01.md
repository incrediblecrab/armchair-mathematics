```python
from collections import Counter
from math import gcd
from random import Random

def rank(cols):
    piv = {}
    for y in cols:
        while y:
            j = y.bit_length()
            if j not in piv:
                piv[j] = y
                break
            y ^= piv[j]
    return len(piv)

def exp_table(k, poly):
    x, out = 1, []
    while x not in out:
        out.append(x)
        x <<= 1
        if x >> k:
            x ^= poly
    assert x == 1 and len(out) == 2**k - 1
    return out

def separator(q, lines):
    # A full-rank binary matrix on EACH line certifies an unrestricted
    # upper bound: each coset of its row space contains at most one member.
    v, k = len(lines), q + 1
    candidates = []
    if q == 4:
        a, b = exp_table(3, 0b1011), exp_table(2, 0b111)
        candidates = [[a[d*i % 7] | (b[d*i % 3] << 3) for i in range(v)]
                      for d in range(1, v) if gcd(d, v) == 1]
    if q == 5:
        a = exp_table(5, 0b100101)
        candidates = [[32 | a[d*i % 31] for i in range(v)] for d in range(1, v)]
    for c in candidates:
        if all(rank(c[i] for i in L) == k for L in lines):
            return c

    rng = Random(20261203 + q)
    inc = [[L for L in lines if i in L] for i in range(v)]
    for restart in range(60):
        c = rng.sample(range(1, 1 << k), v)
        for step in range(400):
            bad = [L for L in lines if rank(c[i] for i in L) != k]
            if not bad:
                return c
            i = rng.choice(rng.choice(bad))
            if step % 13 == 12:
                c[i] = rng.randrange(1, 1 << k)
                continue
            cost = [0] * (1 << k)
            for L in inc[i]:
                span = {0}
                for j in L:
                    if j != i:
                        span |= {z ^ c[j] for z in span}
                for z in span:
                    cost[z] += 1
            choices = [z for z in range(1, 1 << k) if z != c[i]]
            m = min(cost[z] for z in choices)
            c[i] = rng.choice([z for z in choices if cost[z] == m])
    return None

for q, B in [(3, (0,1,3,9)), (4, (0,1,4,14,16)), (5, (0,1,3,8,12,18))]:
    v, k = q*q + q + 1, q + 1
    full = (1 << v) - 1
    lines = [tuple((i+b) % v for b in B) for i in range(v)]
    lm = [sum(1 << x for x in L) for L in lines]
    assert all((lm[i] & lm[j]).bit_count() == 1 for i in range(v) for j in range(i))
    print("q, B:", q, B, flush=True)

    c = separator(q, lines)
    if c is not None:
        rows = [sum(((c[i] >> j) & 1) << i for i in range(v)) for j in range(k)]
        words = [0]
        for row in rows:
            words += [x ^ row for x in words]
        assert len(set(words)) == 1 << k
        hits = [sum(bool(x & L) for L in lm) for x in words if x]
        assert min(hits) == max(hits) == v
        print("separator rows (point 0 = low bit):", [hex(x) for x in rows],
              "nonzero word hit counts:", dict(Counter(hits)), flush=True)
    else:
        print("no separator found within search budget", flush=True)

    # Count exact witness signatures in the clique fixing L_0. Processing
    # each free point counts both choices for it; omission kills its lines.
    w = {full: 1}
    for x in range(v):
        if x in B:
            continue
        keep = full ^ sum(1 << j for j in range(v) if x in lines[j])
        nxt = w.copy()
        for sig, weight in w.items():
            dest = sig & keep
            nxt[dest] = nxt.get(dest, 0) + weight
        w = nxt
    assert all(sig & 1 for sig in w)
    assert sum(w.values()) == 1 << (v-k)
    if q == 3:
        # Independently generate ALL unions and apply the requested recurrence.
        unions = {0}
        for L in lm:
            unions |= {u | L for u in unions}
        inv = {}
        for u in sorted(unions, key=int.bit_count, reverse=True):
            inv[u] = (1 << (v-u.bit_count())) - sum(
                a for z, a in inv.items() if z & u == u)
        by_sig = {sum(1 << j for j,L in enumerate(lm) if L & u == L): a
                  for u,a in inv.items() if u & lm[0] == lm[0]}
        assert by_sig == w
    h = Counter(sig.bit_count() for sig in w)
    assert all(v*n % r == 0 for r,n in h.items())
    print("distinct nonempty unions globally:", sum(v*n//r for r,n in h.items()))
    print("canonical clique: union count", len(w), "total weight", sum(w.values()),
          "shared line index", 0)
    print("canonical counts by number of witness lines:", sorted(h.items()))
    for u in [lm[0], lm[0] | lm[1], full]:
        sig = sum(1 << j for j,L in enumerate(lm) if L & u == L)
        print("union", hex(u), "line indices", [j for j in range(v) if sig >> j & 1],
              "weight", w[sig])
    print(flush=True)
```
