```python
from collections import Counter
from math import gcd
import base64, zlib
import numpy as np

# Apply the same P6-free screen to all inverse-closed connection sets
# of the dihedral groups of orders 20, 22, ..., 30.
def bits(x):
    while x:
        b = x & -x
        yield b.bit_length() - 1
        x ^= b

def permute(mask, perm):
    return sum(1 << perm[i] for i in bits(mask))

def parameters(q):
    m = q // 2
    units = [u for u in range(q) if gcd(u, q) == 1]
    rot_perm = {u: [min(u*j % q, -u*j % q) - 1 for j in range(1, m+1)]
                for u in units}
    ref_perm = {u: [u*j % q for j in range(q)] for u in units}
    # Reflection subsets modulo translations first.
    full = (1 << q) - 1
    canon = [-1] * (1 << q)
    sizes = {}
    for b in range(1 << q):
        if canon[b] >= 0:
            continue
        orbit = {((b << i) | (b >> (q-i))) & full for i in range(q)}
        sizes[b] = len(orbit)
        for t in orbit:
            canon[t] = b
    seen = set()
    for a in range(1 << m):
        if a in seen:
            continue
        images = {u: permute(a, rot_perm[u]) for u in units}
        orbit = set(images.values())
        seen.update(orbit)
        stabilizer = [u for u in units if images[u] == a]
        used = set()
        for b in sizes:
            if b in used:
                continue
            orb = {canon[permute(b, ref_perm[u])] for u in stabilizer}
            used.update(orb)
            yield a, b, len(orbit) * sum(sizes[t] for t in orb)

def connected(A):
    seen = frontier = 1
    while frontier:
        neighbors = 0
        for v in bits(frontier):
            neighbors |= A[v]
        frontier = neighbors & ~seen
        seen |= frontier
    return seen.bit_count() == len(A)

def pentagon(A):
    closed = [v | (1 << i) for i, v in enumerate(A)]
    for a in bits(A[0]):
        for b in bits(A[a] & ~closed[0]):
            for c in bits(A[b] & ~(closed[0] | closed[a])):
                if A[c] & A[0] & ~(closed[a] | closed[b]):
                    return True
    return False

def paths(A):
    count = [0] * 7
    def dfs(v, blocked, j):
        count[j] += 1
        if j == 6:
            return False
        for w in bits(A[v] & ~blocked):
            if not dfs(w, blocked | A[v], j+1):
                return False
        return True
    if dfs(0, 1, 1):
        n = len(A)
        return [n] + [n*count[j]//2 for j in range(2, 7)]

def game(M, S, h):
    n = len(M)
    axes = range(h)
    hit = np.zeros((n,)*h, dtype=bool)
    for i in axes:
        sl = [slice(None)]*h
        sl[i] = 0
        hit[tuple(sl)] = True
    # Relative cop coordinates are r^{-1}g_i. When the robber moves by
    # right multiplication by s, ALL coordinates are multiplied on the
    # LEFT by s^{-1}; {s^{-1}:s in S}=S. Cops move on the RIGHT.
    left = [np.ix_(*([M[s, :]]*h)) for s in S]
    right = [M[:, s].copy() for s in S]
    W = hit.copy()
    rank = 0
    while True:
        R = W.copy()
        for ix in left:
            R &= W[ix]
        R |= hit
        T = R
        for i in axes:
            U = T.copy()
            for p in right:
                U |= np.take(T, p, axis=i, mode="clip")
            T = U
        if np.array_equal(T, W):
            break
        rank += 1
        W = T
        if W.all():
            return n**h, rank, None
    good = W.copy()
    for p in M[1:]:
        good &= W[np.ix_(*([p]*h))]
    return int(good.sum()), rank, (W, R)

hist, raw = Counter(), Counter()
examples = {}
for q in range(10, 16):
    n = 2*q
    # Vertex a+q*b denotes (a,b), the map x -> a+(-1)^b*x on Z/q.
    M = np.array([[(x%q + (1 if x<q else -1)*(y%q)) % q
                   + q*((x//q)^(y//q)) for y in range(n)]
                  for x in range(n)], dtype=np.intp)
    rows = M.tolist()
    full = (1 << n)-1
    tally = Counter()
    for a, b, weight in parameters(q):
        tally["raw"] += weight
        tally["orbits"] += 1
        rot = {i+1 for i in bits(a)}
        S = sorted(rot | {q-i for i in rot} | {q+i for i in bits(b)})
        A = [sum(1 << row[s] for s in S) for row in rows]
        if not connected(A):
            continue
        if not connected([full ^ (mask | (1<<v)) for v, mask in enumerate(A)]):
            continue
        if not pentagon(A):
            continue
        tally["connected_nonjoin_C5"] += 1
        P = paths(A)
        if P is None:
            continue
        k = max(5, 1 + max(i for i, t in enumerate(P, 1) if t))
        h = k-3
        assert P[k-1] == 0
        good, rank, cert = game(M, S, h)
        if good == 0:
            print("HIT: q, rotation distances, reflection offsets, k, P1..P6",
                  q, sorted(rot), list(bits(b)), k, P)
            for phase, table in zip(("cop", "robber"), cert):
                rawbits = np.packbits(~table, bitorder="little").tobytes()
                print(phase, base64.b64encode(zlib.compress(rawbits)).decode())
            raise SystemExit
        assert good == n**h
        c = h
        for t in range(1, h):
            if game(M, S, t)[0]:
                c = t
                break
        key = (k, c, rank)
        hist[key] += 1
        raw[key] += weight
        tally[f"k{k}_c{c}"] += 1
        examples.setdefault(key, (n, sorted(rot), list(bits(b)), P, good))
    assert tally["raw"] == 1 << (q+q//2)
    print("order", n, dict(tally), flush=True)
print("(k,exact c,max cop rounds with k-3 cops): orbits / parameters")
for key in sorted(hist):
    print(key, hist[key], raw[key])
print("Closest k=6 example: (n,rotation distances,reflection offsets,P1..P6,winning starts)")
keys = [key for key in hist if key[0] == 6]
if keys:
    print(max(keys), examples[max(keys)])
```
