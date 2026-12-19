```python
from itertools import combinations
from collections import Counter

n = 11
N = 1 << n
U = range(N)

# P[a,t][x] sends the support of x through i -> a*i+t mod 11.
P = {}
for a in range(1, n):
    for t in range(n):
        p = [0] * N
        for x in range(1, N):
            d = x & -x
            p[x] = p[x ^ d] | (1 << ((a * (d.bit_length() - 1) + t) % n))
        P[a, t] = p

small = [x for x in U if x.bit_count() in (2, 3)]
spaces = sorted({tuple(sorted((u, v, u ^ v))) for u, v in combinations(small, 2)})
low = {d: sum(1 << x for x in U if not (x & d)) for d in (1 << i for i in range(n))}

def matrix_certificate(b, shifts, limit=80000):
    B = [i for i in range(n) if b >> i & 1]
    k = len(B)
    incident = [[j for j, t in enumerate(shifts) if t >> i & 1] for i in range(n)]
    choices = set(range(1, 1 << k))
    cols = [0] * n
    spans = [{0} for _ in shifts]

    def extend(s, x):
        return s | {v ^ x for v in s}

    # Normalize the columns on B to the standard basis by a row operation.
    for j, i in enumerate(B):
        cols[i] = 1 << j
        for e in incident[i]:
            spans[e] = extend(spans[e], cols[i])

    nodes = 0
    def search(sp):
        nonlocal nodes
        nodes += 1
        if all(cols):
            return cols.copy()
        best_i, domain = None, None
        for i in range(n):
            if cols[i]:
                continue
            avail = choices.difference(*(sp[e] for e in incident[i]))
            if not avail:
                return None
            if domain is None or len(avail) < len(domain):
                best_i, domain = i, avail
        for x in sorted(domain):
            if nodes >= limit:
                break
            cols[best_i] = x
            nxt = sp.copy()
            for e in incident[best_i]:
                nxt[e] = extend(sp[e], x)
            answer = search(nxt)
            cols[best_i] = 0
            if answer is not None:
                return answer
        return None

    c = search(spans)
    if c is None:
        return None, nodes
    rows = [sum(((v >> j) & 1) << i for i, v in enumerate(c)) for j in range(k)]
    L = {0}
    for r in rows:
        L = extend(L, r)
    assert len(L) == 1 << k
    assert all(w & t for w in L - {0} for t in shifts)
    return (rows, L), nodes

ranked = []
certs = {}
good_by_b = {}
for k in (4, 5):
    covered = set()
    for b in U:
        if b.bit_count() != k or b in covered:
            continue
        orbit = {p[b] for p in P.values()}
        covered.update(orbit)
        shifts = [P[1, t][b] for t in range(n)]
        shiftset = set(shifts)
        sym = [p for p in P.values() if p[b] in shiftset]
        good = [any((z & t) == 0 for t in shifts) for z in U]
        good_by_b[b] = good
        cert, nodes = matrix_certificate(b, shifts)
        if cert is not None:
            certs[b] = cert[1]
        assert sum((z & b) == b for z in U) == 1 << (n - k)

        # G[x] has bit z set precisely when z XOR x is good.
        G = [0] * N
        G[0] = sum(1 << z for z in U if good[z])
        for x in range(1, N):
            d = x & -x
            prev = G[x ^ d]
            G[x] = ((prev & low[d]) << d) | ((prev >> d) & low[d])

        seen = set()
        counts = []
        raw = 0
        for h in spaces:
            u, v, w = h
            if not (good[u] and good[v] and good[w]) or good[u | v]:
                continue
            raw += 1
            if h in seen:
                continue
            seen.update(tuple(sorted((p[u], p[v], p[w]))) for p in sym)
            count, rem = divmod((G[0] & G[u] & G[v] & G[w]).bit_count(), 4)
            assert rem == 0
            counts.append(count)
            ranked.append((count, k, b, h))
        assert raw == len(seen)
        print("k, B mask, affine orbit, eligible H, inequivalent H, good-coset range:",
              k, b, len(orbit), raw, len(counts),
              (min(counts), max(counts)) if counts else None)
        print("  matrix row masks (bit i = coordinate i):",
              cert[0] if cert else None, "search nodes:", nodes, flush=True)
    assert covered == {x for x in U if x.bit_count() == k}

ranked.sort(key=lambda r: (-r[0], r[1:]))
top = ranked[:24]
print("Global top 24 (k, good cosets):", sorted(Counter((k, c) for c, k, b, h in top).items()))
for k in (4, 5):
    group = [r for r in ranked if r[1] == k]
    print("k, inequivalent instances, covered by matrix:", k, len(group),
          sum(b in certs for _, _, b, _ in group))

# Direct quotient check on the top 24: project the row space, then test
# every distinct pair against a separately enumerated table of good cosets.
excluded = 0
for count, k, b, h in top:
    H = (0,) + h
    def rep(x):
        return min(x ^ a for a in H)
    Q = {rep(z) for z in U}
    good = good_by_b[b]
    Qgood = {z for z in Q if all(good[z ^ a] for a in H)}
    assert len(Q) == 512 and len(Qgood) == count and 0 in Qgood
    if b not in certs:
        print("Unresolved top instance (k,B,H,good cosets):", k, b, h, count)
        continue
    I = {rep(z) for z in certs[b]}
    assert len(I) == 1 << k
    assert all(rep(x ^ y) not in Qgood for x, y in combinations(I, 2))
    excluded += 1
print("Top instances with directly verified quotient obstruction:", excluded, "/", len(top))
```
