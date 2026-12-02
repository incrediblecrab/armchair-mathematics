```python
from itertools import combinations, product
from hashlib import sha256

def bits(mask):
    while mask:
        b = mask & -mask
        yield b.bit_length() - 1
        mask ^= b

def search(a, b):
    n = a * b
    full = (1 << n) - 1
    def vertex(i, j):
        return (i % a) * b + (j % b)
    edges = sorted({tuple(sorted((vertex(i, j), v)))
                    for i, j in product(range(a), range(b))
                    for v in (vertex(i + 1, j), vertex(i, j + 1))})
    ei = {e: k for k, e in enumerate(edges)}
    adj = [0] * n
    edgebit = [[0] * n for _ in range(n)]
    for k, (u, v) in enumerate(edges):
        adj[u] |= 1 << v
        adj[v] |= 1 << u
        edgebit[u][v] = edgebit[v][u] = 1 << k
    assert len(edges) == 2*n and all(x.bit_count() == 4 for x in adj)

    # These permutations cache identical cut tests, not symmetry assumptions on M.
    perms = set()
    for di, dj, si, sj in product(range(a), range(b), (-1, 1), (-1, 1)):
        for swap in range(1 + (a == b)):
            p = [vertex(di + si*(j if swap else i), dj + sj*(i if swap else j))
                 for i, j in product(range(a), range(b))]
            perms.add(tuple(1 << ei[tuple(sorted((p[u], p[v])))] for u, v in edges))
    alive_sets = [full ^ sum(1 << v for v in S)
                  for size in (0, 1, 2) for S in combinations(range(n), size)]

    def matchings(left, holes, m):
        if left.bit_count() == holes:
            yield m
            return
        ub = left & -left
        u = ub.bit_length() - 1
        left ^= ub
        if holes:
            yield from matchings(left, holes - 1, m)
        for v in bits(adj[u] & left):
            yield from matchings(left ^ (1 << v), holes, m | edgebit[u][v])

    def passes(mids):
        backbone = adj.copy()
        pairs = []
        for k in mids:
            u, v = edges[k]
            backbone[u] ^= 1 << v
            backbone[v] ^= 1 << u
            pairs.append((1 << u) | (1 << v))
        pending = set(pairs)
        for alive in alive_sets:
            rest = alive
            while rest:
                wave = rest & -rest
                comp = wave
                while wave:
                    nxt = 0
                    for u in bits(wave):
                        nxt |= backbone[u]
                    wave = nxt & rest & ~comp
                    comp |= wave
                rest ^= comp
                if rest:
                    pending -= {e for e in pending if e & comp and e & rest}
                    if not pending:
                        return True
        return False

    for holes in (0, 2):
        remaining = set(matchings(full, holes, 0))
        total = len(remaining)
        covered = norbits = 0
        survivors = []
        while remaining:
            m = next(iter(remaining))
            mids = tuple(bits(m))
            orbit = {sum(p[k] for k in mids) for p in perms}
            assert orbit <= remaining
            remaining.difference_update(orbit)
            covered += len(orbit)
            norbits += 1
            if passes(mids):
                survivors.append((min(orbit), len(orbit)))
        assert covered == total
        survivors.sort()
        encoded = " ".join(f"{m:x}:{w}" for m, w in survivors)
        passed = sum(w for m, w in survivors)
        print(f"host={a}x{b} uncovered={holes} total={total} orbits={norbits}"
              f" cut_pass={passed} pass_orbits={len(survivors)}"
              f" labelled_orientations_to_test={passed << ((n-holes)//2)}", flush=True)
        print("representatives(hex edge mask:labelled multiplicity):", encoded
              if len(survivors) <= 120 else "sha256=" + sha256(encoded.encode()).hexdigest(),
              flush=True)

for host in ((4, 4), (3, 6), (4, 5)):
    search(*host)
```
