```python
from itertools import combinations, permutations, product
from collections import Counter

V = list(combinations(range(5), 2))
idx = {v: i for i, v in enumerate(V)}
N = [sum(1 << j for j, b in enumerate(V) if set(a).isdisjoint(b)) for a in V]
perms = [[idx[tuple(sorted((p[a], p[b])))] for a, b in V] for p in permutations(range(5))]

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length() - 1
        m ^= b

def paths(g, k):
    def extend(path, allowed):
        if len(path) == k:
            yield path
            return
        v = path[-1]
        rest = allowed & ~g[v] & ~(1 << v)
        for w in bits(g[v] & allowed):
            yield from extend(path + (w,), rest)
    for v in range(len(g)):
        yield from extend((v,), ((1 << len(g)) - 1) ^ (1 << v))

P5 = list(paths(N, 5))
assert not list(paths(N, 6))

# Every admissible pattern contains a vertex-minimal admissible pattern as
# an induced subgraph. At a nonsingleton bag in a minimal layer, deleting
# any port must erase the sole occurrence of a required color. Hence the
# only nonsingleton possibility is {1,2} in one bag and {0} everywhere else.
# Encode sets of ports by bit masks: 1={0}, 2={1}, 4={2}, 6={1,2}.
def minimal_layers():
    for a in product((1, 2, 4), repeat=10):
        if 2 in a and 4 in a:
            yield a
    for i in range(10):
        yield (1,)*i + (6,) + (1,)*(9-i)

def local_witness(a):
    # A P5 ending in color p extends to P6 via any p in the other layer
    # if every other bag on the P5 offers some color different from p.
    for q in P5:
        for p in (2, 4):
            if a[q[-1]] & p and all(a[v] & ~p for v in q[:-1]):
                return q, p

def layer(a):
    v = [(i, p) for i in range(10) for p in (1, 2, 4) if a[i] & p]
    g = [sum(1 << y for y, (j, _) in enumerate(v)
             if x != y and (i == j or N[i] & (1 << j))) for x, (i, _) in enumerate(v)]
    cols = {p: sum(1 << j for j, (_, c) in enumerate(v) if c == p) for p in (2, 4)}
    return v, g, cols

def join(a, b):
    av, ag, ac = a
    bv, bg, bc = b
    n = len(av)
    return ([x | (bc.get(p, 0) << n) for x, (_, p) in zip(ag, av)] +
            [(x << n) | ac.get(p, 0) for x, (_, p) in zip(bg, bv)])

seen = set()
reps = []
local_stats = Counter()
for a in minimal_layers():
    if a in seen:
        continue
    orbit = {tuple(a[i] for i in perm) for perm in perms}
    seen.update(orbit)
    eliminated = local_witness(a) is not None
    local_stats["orbits", eliminated] += 1
    local_stats["labelled", eliminated] += len(orbit)
    if not eliminated:
        reps.append((a, len(orbit), layer(a)))

assert len(seen) == 3**10 - 2*2**10 + 1 + 10
print("oriented Petersen P5 count:", len(P5))
print("minimal layers; eliminated means every opposite layer gives P6:", dict(local_stats))

status = Counter()
examples = []
for i, (a, na, la) in enumerate(reps):
    for j in range(i + 1):
        b, nb, lb = reps[j]
        g = join(la, lb)
        q = next(paths(g, 6), None)
        if q is not None:
            assert all(bool(g[x] & (1 << y)) == (s-r == 1)
                       for r, x in enumerate(q) for s, y in enumerate(q) if r < s)
        else:
            if len(examples) < 10:
                examples.append((a, b))
        status["orbit pairs", q is None] += 1
        status["ordered labelled pairs", q is None] += na * nb * (1 if i == j else 2)

print("remaining pair screen; True means P6-free:", dict(status))
print("P6-free minimal examples:", examples)
print("total ordered labelled minimal pairs:", len(seen)**2)
print("ordered labelled pairs eliminated by local extension alone:",
      len(seen)**2 - sum(w for _, w, _ in reps)**2)
```
