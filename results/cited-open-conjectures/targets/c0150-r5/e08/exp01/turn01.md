```python
from bisect import bisect_right
from functools import cache
from hashlib import sha256
from itertools import combinations, islice
from math import comb, prod
import numpy as np

n, N = 23, 14_828_074
p = 2**61 - 1
L = [None] + [pow(1 - 3**j, -1, p) for j in range(1, n + 1)]
size, code, H, children = [], [], [], []
span = {}

def multiply(a, b):
    out = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i+j] += x*y
    return tuple(x % p for x in out)

def prefixes(weight, lo, hi, ids=(), f=(1,)):
    # f is the product of H for the selected branches; the root supplies z.
    if weight == 0:
        yield ids, f
        return
    for u in range(lo, bisect_right(size, weight, lo, hi)):
        rest = weight - size[u]
        if rest == 0 or rest >= size[u]:
            yield from prefixes(rest, u, hi, ids + (u,), multiply(f, H[u]))

def canonical(ids):
    return "(" + "".join(sorted(code[u] for u in ids)) + ")"

for s in range(1, 12):
    lo = len(size)
    new = sorted((canonical(ids), ids, f) for ids, f in prefixes(s-1, 0, lo))
    assert len({c for c, _, _ in new}) == len(new)
    for c, ids, f in new:
        S = sum(x * L[i] for i, x in enumerate(f, 1)) % p
        H.append((S,) + tuple(-x % p for x in f))
        size.append(s)
        code.append(c)
        children.append(ids)
    span[s] = (lo, len(size))

assert [hi-lo for lo, hi in span.values()] == [1,1,2,4,9,20,48,115,286,719,1842]

# Independent edge-inclusion-exclusion evaluations for two order-23 records.
star = sum((-1)**k * comb(22, k) * L[k+1] * pow(L[1], 22-k, p)
           for k in range(23)) % p
path = [1]
for s in range(1, n+1):
    path.append(sum((-1)**(j-1) * L[j] * path[s-j]
                    for j in range(1, s+1)) % p)
arm = code.index("(" * 11 + ")" * 11)
checked = set()

values = np.empty(N, dtype=np.uint64)
ends, runs, profiles = [], [], []
pos = 0
for s, (lo, hi) in span.items():
    W = np.array([
        [sum(x * L[i+j] for j, x in enumerate(H[u])) % p for u in range(lo, hi)]
        for i in range(1, n-s+1)
    ], dtype=object)
    it = prefixes(22-s, 0, hi)
    start = pos
    while block := list(islice(it, 64)):
        # Object matrices use Python integers: no fixed-width product overflow.
        A = np.array([f for _, f in block], dtype=object)
        residues = ((A @ W) % p).astype(np.uint64)
        for (ids, _), row in zip(block, residues):
            first = max(lo, ids[-1])
            count = hi - first
            values[pos:pos+count] = row[first-lo:]
            if s == 1:
                assert ids == (0,)*21 and int(values[pos]) == star
                checked.add("star")
            if s == 11 and ids == (arm,):
                assert int(values[pos]) == path[n]
                checked.add("path")
            pos += count
            ends.append(pos)
            runs.append((ids, first))
    profiles.append(pos-start)

assert pos == N and checked == {"star", "path"}
print("Records by largest branch size 1..11:", profiles)
print("Star and path residues:", star, path[n])

# Sorting disjoint consecutive residue intervals gives one global sorted stream.
digest = sha256()
ties = []
distinct = pairs = 0
for k in range(16):
    low, high = k << 57, (k+1) << 57
    a = values[(values >= low) & (values < high)]
    a.sort()
    digest.update(a.astype("<u8", copy=False))
    repeated = np.flatnonzero(a[1:] == a[:-1])
    distinct += len(a) - len(repeated)
    for v in np.unique(a[repeated]):
        ranks = np.flatnonzero(values == v)
        records = []
        for rank in map(int, ranks):
            i = bisect_right(ends, rank)
            ids, first = runs[i]
            last = first + rank - (ends[i-1] if i else 0)
            records.append(ids + (last,))
        pairs += comb(len(records), 2)
        ties.append((int(v), records))

print("Records, distinct residues, unordered pairs, tied pairs:",
      pos, distinct, comb(pos, 2), pairs)
print("SHA256 of globally sorted little-endian uint64 residues:", digest.hexdigest())

if ties:
    # Direct coloring DP through weight 253, independent of the modular root formula.
    # Pack q-coefficients in base B. Even after multiplying by D_23, every
    # coefficient through K has magnitude <= 2^23 * binom(K+22,22) < B/2.
    K = comb(n, 2)
    bits = ((1 << n) * comb(K+n-1, n-1)).bit_length() + 1
    B = 1 << bits
    mask = (1 << (bits * (K+1))) - 1
    D = 1
    for j in range(1, n+1):
        D = D * (1 - (B**j)) & mask

    def coloring_state(ids):
        branches = [branch_state(u) for u in ids]
        fixed = []
        for c in range(K+1):
            t = 1
            for total, child_fixed in branches:
                t = t * (total - child_fixed[c]) & mask
            fixed.append((t << (c*bits)) & mask)
        return sum(fixed) & mask, fixed

    @cache
    def branch_state(u):
        return coloring_state(children[u])

    def numerator(ids, residue):
        v = coloring_state(ids)[0] * D & mask
        coeff = []
        for _ in range(K+1):
            d = v & (B-1)
            if d >= B//2:
                d -= B
            coeff.append(d)
            v = (v-d) >> bits
        assert (sum(c * pow(3, j, p) for j, c in enumerate(coeff))
                - residue * prod(1-3**j for j in range(1, n+1))) % p == 0
        return tuple(coeff)

    for residue, records in ties:
        exact = [(canonical(ids), numerator(ids, residue)) for ids in records]
        for (a, f), (b, g) in combinations(exact, 2):
            assert a != b
            if f == g:
                print("COUNTEREXAMPLE:", a, b, "D23*S coefficients low to high:", f)
            else:
                j = next(j for j in range(K+1) if f[j] != g[j])
                print("Resolved modular tie:", residue, a, b,
                      "first unequal numerator coefficient:", j, f[j], g[j])
```
