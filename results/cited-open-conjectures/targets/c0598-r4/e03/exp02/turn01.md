```python
from collections import Counter
from itertools import combinations
import hashlib
import numpy as np

def x(i, j): return 5*(i % 5) + j % 5
def y(k, l): return 25 + 5*(k % 5) + l % 5

V = (1 << 50) - 1
N = [0]*50
def edge(a, b):
    N[a] |= 1 << b
    N[b] |= 1 << a

T = [0]*50
for i in range(5):
    for j in range(5):
        edge(x(i,j), x(i,j+1))
        edge(y(i,j), y(i,j+2))
        for k in range(5):
            edge(x(i,j), y(k,j+i*k))
        T[x(i,j)] = x(i+1,j)
        T[y(i,j)] = y(i,j+i)

assert all(n.bit_count() == 7 for n in N)
assert all(((N[a] >> b) & 1) == ((N[T[a]] >> T[b]) & 1)
           for a in range(50) for b in range(50))

orbits = []
seen = 0
for v in range(50):
    if (seen >> v) & 1:
        continue
    o, w = 0, v
    while not (o >> w) & 1:
        o |= 1 << w
        w = T[w]
    assert w == v
    orbits.append(o)
    seen |= o

assert Counter(o.bit_count() for o in orbits) == {1:5, 5:9}
inv = [0]
for o in orbits:
    if o != 1 << y(0,0):  # Fix the complement ambiguity.
        inv += [s | o for s in inv]
cuts = inv + [s ^ (o & -o) for o in orbits if o.bit_count() == 5 for s in inv]
assert len(inv) == 8192 and len(set(cuts)) == len(cuts) == 81920

def switched(s):
    return [n ^ ((V ^ s) if (s >> v) & 1 else s) for v,n in enumerate(N)]

def connected(g):
    reached = todo = 1
    while todo and reached != V:
        bit = todo & -todo
        new = g[bit.bit_length()-1] & ~reached
        todo = (todo ^ bit) | new
        reached |= new
    return reached == V

def pack(a):
    return int.from_bytes(np.packbits(a, bitorder="little").tobytes(), "little")

a = np.array(cuts, dtype=np.uint64)
ones = [pack(((a >> v) & 1).astype(np.uint8)) for v in range(50)]
universe = (1 << len(cuts)) - 1
zeros = [universe ^ b for b in ones]
low = (1 << len(inv)) - 1
def counts(b):
    return ((b & low).bit_count(), (b >> len(inv)).bit_count())

pending = pack(np.fromiter((connected(switched(s)) for s in cuts), dtype=np.uint8))
print("Columns: invariant, perturbed. Connected:", counts(pending), flush=True)

def find_path(g, pool):
    def extend(path, available):
        v = path[-1]
        choices = available & g[v]
        if len(path) == 6:
            return path + ((choices & -choices).bit_length()-1,) if choices else None
        after = available & ~g[v]
        while choices:
            bit = choices & -choices
            choices ^= bit
            hit = extend(path + (bit.bit_length()-1,), after)
            if hit is not None:
                return hit
    starts = pool
    while starts:
        bit = starts & -starts
        starts ^= bit
        hit = extend((bit.bit_length()-1,), pool ^ bit)
        if hit is not None:
            return hit

def dominating_four(g):
    closed = [n | (1 << v) for v,n in enumerate(g)]
    for i,j,k,l in combinations(range(50), 4):
        if closed[i] | closed[j] | closed[k] | closed[l] == V:
            return (i,j,k,l)

p7 = free = dominated = 0
templates = 0
digest = hashlib.sha256()
while pending:
    bit = pending & -pending
    idx = bit.bit_length()-1
    s = cuts[idx]
    g = switched(s)
    sides = sorted((s, V ^ s), key=int.bit_count, reverse=True)
    path = find_path(N, sides[0]) or find_path(N, sides[1]) or find_path(g, V)
    if path is None:
        free |= bit
        quad = dominating_four(g)
        if quad is not None:
            dominated |= bit
        else:
            print("GAME SOLVER NEEDED: cut mask", hex(s), flush=True)
        pending ^= bit
        continue

    assert len(set(path)) == 7
    assert all(((g[u] >> v) & 1) == (j == i+1)
               for i,u in enumerate(path) for j,v in enumerate(path) if i < j)
    # Agreement on these seven cut bits, even up to complement, preserves
    # all 21 tested adjacencies. Certify every matching cut at once.
    same = opposite = pending
    pattern = 0
    for i,v in enumerate(path):
        b = (s >> v) & 1
        pattern |= b << i
        same &= ones[v] if b else zeros[v]
        opposite &= zeros[v] if b else ones[v]
    covered = same | opposite
    assert covered & bit
    p7 |= covered
    pending ^= covered
    templates += 1
    digest.update(bytes((*path, pattern)))
    if templates == 1:
        print("First witness (cut, ordered path):", hex(s), path, flush=True)

print("Connected with certified induced P7:", counts(p7))
print("Connected P7-free:", counts(free))
print("Connected P7-free with dominating quadruple:", counts(dominated))
print("Connected P7-free without dominating quadruple:", counts(free & ~dominated))
print("Ordered path templates:", templates, "SHA256:", digest.hexdigest())
```
