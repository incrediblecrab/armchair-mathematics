```python
from itertools import combinations, combinations_with_replacement
from collections import Counter

# Point x+16b has low bits equal to the polynomial coefficients of x.
def alpha(p):
    x = p & 15
    return (p & 16) | ((x << 1) ^ (19 if x & 8 else 0))

def bits(s):
    while s:
        b = s & -s
        yield b.bit_length() - 1
        s ^= b

lines = sorted({tuple(sorted((p, q, p ^ q)))
                for p, q in combinations(range(1, 32), 2)})
idx = {L: i for i, L in enumerate(lines)}
perm = [idx[tuple(sorted(map(alpha, L)))] for L in lines]
orbits, oid = [], {}
for i in range(len(lines)):
    if i not in oid:
        O, j = [], i
        while j not in oid:
            oid[j] = len(orbits)
            O.append(j)
            j = perm[j]
        assert j == i
        orbits.append(O)
assert len(lines) == 155 and sorted(map(len, orbits)) == [5] + [15]*10
print("orbit representatives (bit 0 first):", [lines[O[0]] for O in orbits])

pointsets = [sum(1 << p for p in L) for L in lines]
adj = [sum(1 << j for j, T in enumerate(pointsets) if not S & T)
       for S in pointsets]
closed = [a | (1 << i) for i, a in enumerate(adj)]
assert all(a.bit_count() == 112 for a in adj)
orbbit = [1 << oid[i] for i in range(155)]
nmask = 1 << len(orbits)
exact = [0]*nmask
witness = {}
per_plane = []

# The first two path lines span a unique hyperplane. Lines 4,5,6
# meet both, and line 3 meets the skew lines 5,6, so all six lie in it.
for normal in range(1, 32):
    H = [i for i, L in enumerate(lines)
         if all((normal & p).bit_count() % 2 == 0 for p in L)]
    assert len(H) == 35
    A = [sum(1 << j for j, v in enumerate(H) if adj[u] >> v & 1)
         for u in H]
    ob = [orbbit[u] for u in H]
    before = sum(exact)
    def extend(path, allowed, support):
        u = path[-1]
        cand = A[u] & allowed
        if len(path) == 5:
            # One orientation per induced path.
            for v in bits(cand & (-2 << path[0])):
                m = support | ob[v]
                exact[m] += 1
                if m not in witness:
                    witness[m] = tuple(H[t] for t in (*path, v))
            return
        rest = allowed & ~A[u]
        for v in bits(cand):
            extend((*path, v), rest, support | ob[v])
    for u in range(len(H)):
        extend((u,), ((1 << len(H))-1) ^ (1 << u), ob[u])
    per_plane.append(sum(exact) - before)
assert len(set(per_plane)) == 1
for m, P in witness.items():
    assert len(set(P)) == 6 and m == sum({orbbit[v] for v in P})
    assert all(bool(adj[P[i]] >> P[j] & 1) == (j == i+1)
               for i, j in combinations(range(6), 2))

contained = exact.copy()
for i in range(len(orbits)):
    b = 1 << i
    for m in range(nmask):
        if m & b:
            contained[m] += contained[m ^ b]
free = [m for m in range(nmask) if not contained[m]]
minimal = [m for m in witness if all(not contained[m ^ (1 << i)] for i in bits(m))]
maximal = [m for m in free if all(contained[m | (1 << i)]
                                   for i in bits((nmask-1) ^ m))]
print("P6 per hyperplane, total, distinct exact supports:",
      per_plane[0], sum(exact), len(witness))
print("minimal P6 supports:", sorted(minimal))
print("P6-free masks including empty:", len(free), "maximal:", maximal)

obs = [sum(1 << v for v in O) for O in orbits]
def vertices(m):
    return sum(obs[i] for i in bits(m))

def connected(S):
    reached = frontier = S & -S
    while frontier:
        nb = 0
        for u in bits(frontier):
            nb |= adj[u]
        frontier = nb & S & ~reached
        reached |= frontier
    return bool(S) and reached == S

status, orders, residual, disconnected = Counter(), Counter(), [], []
dom_examples = []
for m in free:
    if not m:
        continue
    S = vertices(m)
    if not connected(S):
        disconnected.append(m)
        continue
    V = list(bits(S))
    missed = [S & ~closed[v] for v in V]
    one = any(not s for s in missed)
    two = any(not (a & b) for a, b in combinations_with_replacement(missed, 2))
    triples = 0
    first = None
    for i, a in enumerate(missed):
        for j in range(i, len(V)):
            ab = a & missed[j]
            for k in range(j, len(V)):
                if not (ab & missed[k]):
                    triples += 1
                    if first is None:
                        first = (V[i], V[j], V[k])
    gamma = 1 if one else 2 if two else 3 if triples else ">3"
    status[gamma] += 1
    orders[len(V)] += 1
    if not triples:
        residual.append(m)
    elif m in maximal:
        assert S & ~(closed[first[0]] | closed[first[1]] | closed[first[2]]) == 0
        dom_examples.append((m, len(V), first, triples))
print("nonempty disconnected P6-free:", disconnected)
print("connected by graph order:", sorted(orders.items()))
print("connected by domination number:", dict(status))
print("maximal connected masks with dominating triple (mask,n,line IDs,count incl repeats):",
      dom_examples)
print("remaining for unrestricted three-cop game:", residual)
```
