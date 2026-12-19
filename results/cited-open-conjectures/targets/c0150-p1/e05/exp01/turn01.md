```python
from collections import defaultdict
from functools import cache
from itertools import combinations
import networkx as nx
import numpy as np

p = (1 << 61) - 1
inv = [0] + [pow(1 - (1 << k), -1, p) for k in range(1, 31)]

def root_code(adj, u, parent=-1):
    return tuple(sorted(root_code(adj, v, u) for v in adj[u] if v != parent))

@cache
def rooted_eval(code):
    # P(q^i) counts colorings with root color i; F = L(P).
    poly = [0, 1]
    for child in code:
        cp, cf = rooted_eval(child)
        prod = [0] * (len(poly) + len(cp) - 1)
        for k, x in enumerate(poly):
            prod[k] += x * cf
            for j in range(1, len(cp)):
                prod[k+j] -= x * cp[j]
        poly = [x % p for x in prod]
    return tuple(poly), sum(x * inv[k] for k, x in enumerate(poly)) % p

def edge_ie(adj):
    n = len(adj)
    edges = [(u, v) for u in range(n) for v in adj[u] if u < v]
    total = 0
    for mask in range(1 << len(edges)):
        parent = list(range(n))
        def find(u):
            while parent[u] != u:
                u = parent[u]
            return u
        for j, (u, v) in enumerate(edges):
            if (mask >> j) & 1:
                parent[find(u)] = find(v)
        sizes = defaultdict(int)
        for u in range(n):
            sizes[find(u)] += 1
        term = (-1)**mask.bit_count()
        for k in sizes.values():
            term = term * inv[k] % p
        total += term
    return total % p

U = np.uint64
P, M31, M30 = U(p), U((1 << 31)-1), U((1 << 30)-1)
s1, s30, s31, s61 = map(U, (1, 30, 31, 61))

def mulrow(x, lo, hi):
    xl, xh = x & M31, x >> s31
    mid = xl * hi + xh * lo
    t = xl * lo + ((mid & M30) << s31) + (mid >> s30) + ((xh * hi) << s1)
    t = (t & P) + (t >> s61)
    return np.where(t >= P, t - P, t)

samples = np.array([0, 1, (1<<31)-1, 1<<31, p-1, p-2, p//3, p//7], dtype=U)
for x in samples:
    assert mulrow(x, samples & M31, samples >> s31).tolist() == [
        int(x)*int(y) % p for y in samples
    ]

trees, vals, lows, highs = {}, {}, {}, {}
expected = (1, 1, 1, 2, 3, 6, 11, 23, 47, 106, 235, 551, 1301, 3159, 7741)
for n in range(1, 16):
    graphs = [nx.empty_graph(1)] if n == 1 else nx.nonisomorphic_trees(n)
    trees[n], fs = [], []
    for g in graphs:
        adj = tuple(tuple(g[u]) for u in range(n))
        trees[n].append(adj)
        f = rooted_eval(root_code(adj, 0))[1]
        if n <= 8:
            assert f == edge_ie(adj)
        fs.append(f)
    assert len(fs) == expected[n-1]
    vals[n] = np.array(fs, dtype=U)
    lows[n], highs[n] = vals[n] & M31, vals[n] >> s31

def rows(n):
    for a in range(max(1, n-15), n//2 + 1):
        b = n-a
        for i, x in enumerate(vals[a]):
            j = i if a == b else 0
            yield a, i, b, j, mulrow(x, lows[b][j:], highs[b][j:])

@cache
def roots(side):
    n, i = side
    adj = trees[n][i]
    return {root_code(adj, u): u for u in range(n)}

def choices(pair):
    A, B = pair
    for ca, u in roots(A).items():
        for cb, v in roots(B).items():
            if A != B or u <= v:
                yield tuple(sorted(ca + cb)), (u, v)

def join(pair, uv):
    (a, i), (b, j) = pair
    u, v = uv
    adj = [list(row) for row in trees[a][i]]
    adj += [[a+y for y in row] for row in trees[b][j]]
    adj[u].append(a+v)
    adj[a+v].append(u)
    return adj

def edges(adj):
    return [(u, v) for u in range(len(adj)) for v in adj[u] if u < v]

print("side counts:", expected, "total:", sum(expected), flush=True)
print("order, unordered side pairs, distinct product residues, minimum gap, tied groups",
      flush=True)
total_pairs = total_tied_pairs = matches = survivors = 0
for n in range(2, 31):
    count = sum(
        len(vals[a])*len(vals[n-a]) if 2*a != n else len(vals[a])*(len(vals[a])+1)//2
        for a in range(max(1, n-15), n//2+1)
    )
    # Partition by the high bits to bound peak sorting memory. Equal residues
    # are necessarily in the same partition.
    bits = 0 if count < 5_000_000 else (1 if count < 10_000_000 else 3)
    seen, excess, gap, prev, hits = 0, 0, None, None, set()
    for bucket in range(1 << bits):
        buf = bytearray()
        for a, i, b, j, r in rows(n):
            if bits:
                r = r[(r >> U(61-bits)) == U(bucket)]
            buf.extend(r.tobytes())
        v = np.frombuffer(buf, dtype=U)
        v.sort()
        seen += len(v)
        if len(v):
            if prev is not None:
                d = int(v[0]) - prev
                gap = d if gap is None else min(gap, d)
            prev = int(v[-1])
        for start in range(1, len(v), 250_000):
            block = v[start-1:start+250_000]
            delta = block[1:] - block[:-1]
            d = int(delta.min())
            gap = d if gap is None else min(d, gap)
            if d == 0:
                repeated = block[1:][delta == 0]
                excess += len(repeated)
                hits.update(map(int, repeated))
        del v, buf
    assert seen == count
    total_pairs += count
    print(n, count, count-excess, gap, len(hits), flush=True)
    if not hits:
        continue
    groups = defaultdict(list)
    wanted = np.array(sorted(hits), dtype=U)
    for a, i, b, j, r in rows(n):
        for k in np.flatnonzero(np.isin(r, wanted)):
            groups[int(r[k])].append(((a, i), (b, j+int(k))))
    assert sum(len(group)-1 for group in groups.values()) == excess
    for residue, group in groups.items():
        total_tied_pairs += len(group)*(len(group)-1)//2
        for left, right in combinations(group, 2):
            by_branches = defaultdict(list)
            for key, uv in choices(left):
                by_branches[key].append(uv)
            for key, wz in choices(right):
                for uv in by_branches.get(key, ()):
                    matches += 1
                    g, h = join(left, uv), join(right, wz)
                    if min(root_code(g, u) for u in range(n)) != min(root_code(h, u) for u in range(n)):
                        survivors += 1
                        print("NONISOMORPHIC SURVIVOR, not yet certified:",
                              n, residue, edges(g), edges(h), flush=True)

assert total_pairs == sum(expected)*(sum(expected)+1)//2
print("different-side-pair stage: pairs, pairwise residue ties, branch matches, "
      "nonisomorphic survivors:", total_pairs, total_tied_pairs, matches, survivors)
```
