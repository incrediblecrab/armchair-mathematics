```python
from collections import Counter
from fractions import Fraction
from math import factorial, prod
import numpy as np

def partitions(n, lo=1):
    if n == 0:
        yield ()
    for k in range(lo, n + 1):
        for rest in partitions(n - k, k):
            yield (k,) + rest

def split(p):
    return len(set(p)) == len(p) and all(k % 2 for k in p)

def class_of(s):
    cycles, seen = [], set()
    for i in range(len(s)):
        if i not in seen:
            c, j = [], i
            while j not in seen:
                c.append(j)
                seen.add(j)
                j = s[j]
            assert j == i
            cycles.append(c)
    cycles.sort(key=len)
    p = tuple(map(len, cycles))
    if not split(p):
        return p, 0
    labels = sum(cycles, [])
    return p, sum(x > y for i, x in enumerate(labels) for y in labels[i+1:]) % 2

def label(k):
    p, e = k
    text = ".".join(str(i) if a == 1 else f"{i}^{a}" for i, a in Counter(p).items())
    return text + (("-" if e else "+") if split(p) else "")

def run(n):
    d = n - (1 if n == 9 else 2)
    m = d // 2
    H = factorial(n) // 2
    G = 2**(m*(m-1)) * (2**m + (-1 if n == 9 else 1)) * prod(4**i-1 for i in range(1, m))
    degree, rem = divmod(G, H)
    assert rem == 0
    full = (1 << n) - 1

    def enc(v):
        if n == 12 and v & (1 << (n-1)):
            v ^= full
        return v >> 1

    words = [(z << 1) | (z.bit_count() % 2) for z in range(1 << d)]
    assert all(enc(v) == z for z, v in enumerate(words))
    assert sum(v.bit_count() % 4 == 0 for v in words) == (136 if n == 9 else 496)

    def coord(s):
        return np.array([enc(sum(1 << s[i] for i in range(n) if v & (1 << i)))
                         for v in words], dtype=np.uint16)

    swap = list(range(n))
    swap[1], swap[2] = swap[2], swap[1]
    rot = [(i+1) % n for i in range(n)]
    w = 63
    symmetry = np.array([enc(v ^ (w if (v & w).bit_count() % 2 else 0))
                         for v in words], dtype=np.uint16)
    gens = [(coord(swap), 1), (coord(rot), (n-1) % 2), (symmetry, 1)]

    # x_i is the transported difference e_0+e_i. The unordered set of
    # pair differences has stabilizer S_n: polar pairing 1 detects
    # intersecting edges, and the stars recover the vertices of K_n.
    L, R = np.triu_indices(n, 1)
    X = np.empty((degree, n), dtype=np.uint16)
    parity = np.empty(degree, dtype=np.uint8)
    X[0] = [enc(1 ^ (1 << i)) for i in range(n)]
    parity[0] = 0
    seen = {np.sort(X[0, L] ^ X[0, R]).tobytes()}
    start, size = 0, 1
    while start < size:
        end = min(start + 1024, size)
        for tab, bit in gens:
            new = tab[X[start:end]]
            keys = np.ascontiguousarray(new[:, L] ^ new[:, R])
            keys.sort(axis=1)
            for i, row in enumerate(keys):
                key = row.tobytes()
                if key not in seen:
                    assert size < degree
                    seen.add(key)
                    X[size] = new[i]
                    parity[size] = int(parity[start+i]) ^ bit
                    size += 1
        start = end
    assert size == degree
    del seen
    # Right-compose odd transporters with the coordinate transposition
    # (1,2). All labeled representatives now belong to Omega.
    odd = np.flatnonzero(parity)
    X[odd, 1], X[odd, 2] = X[odd, 2], X[odd, 1]

    tabs, central_H = {}, {}
    for p in partitions(n):
        if (n - len(p)) % 2:
            continue
        s, j = [], 0
        for k in p:
            s.extend(list(range(j+1, j+k)) + [j])
            j += k
        z = prod(k**a * factorial(a) for k, a in Counter(p).items())
        for e in range(2 if split(p) else 1):
            t = [swap[s[swap[i]]] for i in range(n)] if e else s
            assert class_of(t) == (p, e)
            tabs[p, e] = coord(t)
            central_H[p, e] = z if split(p) else z // 2
    assert sum(Fraction(1, z) for z in central_H.values()) == 1

    # f[a][b] counts fixed cosets whose transported element is in
    # H-class b. It equals |C_G(a)|/|C_H(b)| whenever b is hit.
    identity = ((1,)*n, 0)
    f = {a: Counter() for a in tabs}
    f[identity][identity] = degree
    edge_mask = ((1 << L) | (1 << R)).astype(np.uint16)
    vertex = {1 << i: i for i in range(n)}
    for start in range(0, degree, 1024):
        Z = X[start:start+1024]
        rows = np.arange(len(Z))[:, None]
        lookup = np.zeros((len(Z), 1 << d), dtype=np.uint16)
        lookup[rows, Z[:, L] ^ Z[:, R]] = edge_mask
        for a, tab in tabs.items():
            if a == identity:
                continue
            images = lookup[rows, tab[Z[:, 1:]]]
            # A fixed frame is exactly one for which all n-1 image
            # edges share an endpoint. This also recovers the permutation.
            common = np.bitwise_and.reduce(images, axis=1)
            for r in np.flatnonzero(common):
                root = int(common[r])
                s = [vertex[root]] + [vertex[int(b) ^ root] for b in images[r]]
                assert len(set(s)) == n
                f[a][class_of(s)] += 1

    print(f"n={n} |G|={G} |H|={H} degree={degree}", flush=True)
    F, used = Fraction(0), set()
    for a in tabs:
        if a in used:
            continue
        support = set(f[a])
        assert a in support and not used.intersection(support)
        assert all(set(f[b]) == support for b in support)
        orders = {f[b][c] * central_H[c] for b in support for c in support}
        assert len(orders) == 1
        C = orders.pop()
        assert G % C == 0
        print(" = ".join(label(b) for b in sorted(support)), ":", C)
        F += Fraction(1, C)
        used.update(support)
    assert used == set(tabs)
    delta = 1 - F
    D = delta * G
    assert D.denominator == 1
    print("H-classes:", len(tabs), "distinct G-classes hit:",
          len({frozenset(row) for row in f.values()}))
    print("F =", F, "delta =", delta, "D =", D,
          "325D-89|G| =", 325*D-89*G, flush=True)

for n in (9, 12):
    run(n)
```
