```python
from itertools import combinations, permutations
from collections import Counter
from hashlib import sha256
from math import isqrt
import numpy as np

M = 8191
words = np.arange(M + 1, dtype=np.uint16)
wt = np.array([x.bit_count() for x in range(M + 1)], dtype=np.uint8)

def compatible(x, y):
    return ((x & y) != 0) & ((x & (M ^ y)) != 0) & ((y & (M ^ x)) != 0)

def decode(columns, k):
    return tuple(sum(((v >> i) & 1) << j for j, v in enumerate(columns))
                 for i in range(k))

# Regenerate the middle-case catalogue in canonical incidence-column form.
five = [x for x in range(M + 1) if x.bit_count() == 5]
level = [bytes(13)]
counts = []
for k in range(1, 6):
    tables = [bytes(sum(((v >> p[i]) & 1) << i for i in range(k))
                    if v < (1 << k) else v for v in range(256))
              for p in permutations(range(k))]
    seen, nxt = set(), []
    for cols in level:
        old = decode(cols, k - 1)
        for z in five:
            if any((z & t).bit_count() not in (1, 2) for t in old):
                continue
            key = bytes(sorted(v | (((z >> j) & 1) << (k - 1))
                               for j, v in enumerate(cols)))
            if key in seen:
                continue
            orbit = {bytes(sorted(key.translate(t))) for t in tables}
            seen.update(orbit)
            rep = min(orbit)
            base = (0,) + tuple(M ^ t for t in decode(rep, k))
            edges = [a ^ b for a, b in combinations(base, 2)]
            if all(compatible(e, f) for e, f in combinations(edges, 2)):
                nxt.append(rep)
    level = sorted(nxt)
    counts.append(len(level))
print("canonical star counts:", counts, flush=True)
assert counts == [1, 2, 6, 23, 136]

def graph(base):
    pairs = list(combinations(base, 2))
    allowed = (wt >= 6) & (wt <= 8)
    for a, b in pairs:
        allowed &= compatible(words, a ^ b)
    cand = words.copy()
    for a in base:
        cand = cand[allowed[cand ^ a]]
    x, y = cand[:, None], cand[None, :]
    adj = allowed[x ^ y]
    for a, b in pairs:
        ok = compatible(x ^ a, y ^ b)
        adj &= ok & ok.T
    assert np.array_equal(adj, adj.T) and not adj.diagonal().any()
    return [int.from_bytes(row.tobytes(), "little")
            for row in np.packbits(adj, axis=1, bitorder="little")]

# Produce explicit refutation trees for the SAT relaxation
# "select >=11 vertices, with no nonedge selected".
# A node branches on vertices; the unsplit remainder has a certificate
# partitioning it into fewer independent sets than the required clique size.
def produce(nb, pool, need):
    assert need > 0, "an 11-clique survived"
    remaining, terminal, late = pool, [], []
    while remaining:
        avail, block = remaining, 0
        while avail:
            bit = avail & -avail
            i = bit.bit_length() - 1
            block |= bit
            remaining ^= bit
            avail &= ~bit & ~nb[i]
            if len(terminal) == need - 1:
                late.append(i)
        if len(terminal) < need - 1:
            terminal.append(block)
    branches = []
    for i in reversed(late):
        pool ^= 1 << i
        branches.append((i, produce(nb, pool & nb[i], need - 1)))
    return terminal, branches

# Independent checker: no coloring heuristic or search. Each branch
# accounts for all cliques containing that vertex but no earlier one.
digest, stats = sha256(), Counter()
def check(nb, pool, need, certificate):
    blocks, branches = certificate
    assert need >= 1 and len(blocks) < need
    stats["nodes"] += 1
    stats["terminal independent sets"] += len(blocks)
    digest.update(bytes([len(blocks)]))
    digest.update(len(branches).to_bytes(2, "little"))
    for v, child in branches:
        assert 0 <= v < len(nb) and (pool >> v) & 1
        digest.update(v.to_bytes(2, "little"))
        pool &= ~(1 << v)
        check(nb, pool & nb[v], need - 1, child)
    for block in blocks:
        assert block and (block & pool) == block
        digest.update(block.to_bytes((len(nb) + 7) // 8, "little"))
        pool ^= block
        members = block
        while members:
            bit = members & -members
            assert not (nb[bit.bit_length() - 1] & block)
            members ^= bit
    assert pool == 0

sizes, largest = [], 0
for cols in level:
    base = (0,) + tuple(M ^ z for z in decode(cols, 5))
    nb = graph(base)
    pool = (1 << len(nb)) - 1
    cert = produce(nb, pool, 11)
    before = stats["nodes"]
    digest.update(cols)
    check(nb, pool, 11, cert)
    sizes.append(len(nb))
    largest = max(largest, stats["nodes"] - before)
print("middle UNSAT certificates checked:", len(sizes))
print("candidate range:", min(sizes), max(sizes))
print("proof statistics:", dict(stats), "largest tree:", largest)
print("checked middle certificate stream SHA-256:", digest.hexdigest())

hits = [(i, isqrt(1 + 24*i)) for i in range(100)
        if isqrt(1 + 24*i)**2 == 1 + 24*i]
print("Q(100;24,1):", len(hits), "exact (index,root) certificate:", hits)
```
