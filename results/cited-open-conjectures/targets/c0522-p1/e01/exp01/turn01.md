```python
from itertools import batched, product
from math import comb
import numpy as np

def canon(word, cycle):
    if not cycle:
        return min(word, word[::-1])
    return min(s[i:] + s[:i] for s in (word, word[::-1])
               for i in range(len(s)))

# Each deletion component is a colored path (including an isolate) or cycle.
types = []
for n in range(1, 11):
    for cycle in range(1 + (n >= 3)):
        for letters in product("01", repeat=n):
            w = "".join(letters)
            if max(w.count("0"), w.count("1")) <= 5 and w == canon(w, cycle):
                types.append((cycle, w))
index = {t: i for i, t in enumerate(types)}
flip = str.maketrans("01", "10")
swap = [index[c, canon(w.translate(flip), c)] for c, w in types]
sizes = [(len(w), w.count("0"), w.count("1")) for _, w in types]

def candidates(a=5, b=5, start=0, parts=()):
    if a + b == 0:
        other = tuple(sorted(swap[i] for i in parts))
        if parts > other:
            return
        nxt = [0, 5]
        edges = []
        for i in parts:
            cycle, word = types[i]
            path = []
            for ch in word:
                side = int(ch)
                path.append(nxt[side])
                nxt[side] += 1
            edges.extend(zip(path, path[1:]))
            if cycle:
                edges.append((path[-1], path[0]))
        yield edges, 1 + (parts != other)
        return
    for i in range(start, len(types)):
        n, r, s = sizes[i]
        if n > a + b:
            break
        if r <= a and s <= b:
            yield from candidates(a-r, b-s, i, parts+(i,))

# State (a,b,q): triangle occupancies and the mask on the two five-sets.
# For fixed triangle endpoints x,y in S, deleting them subtracts STEP.
def key(a, b, q):
    return (4*a + b)*1024 + q

FULL = key(3, 3, 1023)
STEP = key(1, 1, 0)
eight = np.array([key(a,b,q) for a,b in product(range(4), repeat=2)
                  for q in range(1024) if a+b+q.bit_count() == 8])
xy = np.array([h for h in eight if h//4096 and (h//1024)%4])
mult = np.array([comb(2, h//4096-1)*comb(2, (h//1024)%4-1) for h in xy])
assert mult.sum() == comb(14, 6)

def counts(batch):
    B = len(batch)
    adj = np.ones((10, 10, B), dtype=bool)
    for j, (edges, _) in enumerate(batch):
        for u, v in edges:
            adj[u,v,j] = adj[v,u,j] = False
    # int32 is exact: even K16 has only 15!! = 2,027,025 perfect matchings.
    p = np.zeros((4, 4, 1024, B), dtype=np.int32)
    base = p[0,0]
    base[0] = 1
    for q in range(1, 1024):
        if q.bit_count() % 2:
            continue
        bit = q & -q
        u = bit.bit_length()-1
        rest = q ^ bit
        t = rest
        while t:
            bit = t & -t
            base[q] += adj[u, bit.bit_length()-1] * base[rest ^ bit]
            t ^= bit
    for a, b in product(range(4), repeat=2):
        if not (a or b):
            continue
        out = p[a,b]
        if a:
            if a >= 2:
                out += (a-1)*p[a-2,b]
            if b:
                out += b*p[a-1,b-1]
            prev, neighbors = p[a-1,b], range(5, 10)
        else:
            if b >= 2:
                out += (b-1)*p[0,b-2]
            prev, neighbors = p[0,b-1], range(5)
        for v in neighbors:
            shape = (-1, 2, 1 << v, B)
            out.reshape(shape)[:,1] += prev.reshape(shape)[:,0]
    return p.reshape(FULL+1, B)

stats = np.zeros((11, 6), dtype=np.int64)
using_total = forced_total = 0
min_avoiding = 2_027_026
first_survivor = None
for batch in batched(candidates(), 192):
    p = counts(batch)
    assert not p[key(3,0,31)].any() and not p[key(0,3,31 << 5)].any()
    assert np.all(p[FULL] > p[FULL-STEP])  # A perfect matching survives deletion.
    using = p[xy-STEP]
    avoiding = p[xy] - using
    assert np.all(avoiding >= 0)
    forced = (using > 0) & (avoiding == 0)
    witness = forced & (p[FULL ^ xy] > 0)
    extendable = (p[FULL] > 0) & np.all(
        (p[eight] > 0) == (p[FULL ^ eight] > 0), axis=0)
    using_total += int(mult @ np.count_nonzero(using, axis=1))
    forced_total += int(mult @ np.count_nonzero(forced, axis=1))
    min_avoiding = min(min_avoiding, int(np.min(
        avoiding, where=using > 0, initial=2_027_026)))
    f, w = forced.any(axis=0), witness.any(axis=0)
    for j, (edges, weight) in enumerate(batch):
        stats[len(edges)] += (1, weight, extendable[j], f[j], w[j],
                              extendable[j] and w[j])
        if extendable[j] and w[j] and first_survivor is None:
            h = int(xy[np.flatnonzero(witness[:,j])[0]])
            first_survivor = (edges, (h//4096, (h//1024)%4, h%1024),
                              int(p[h,j]), int(p[h-STEP,j]), int(p[FULL^h,j]))

print("deleted | reps (side swap allowed) | reps (sides fixed) |",
      "4-extendable | xy forced somewhere | xy witness | extendable with xy witness")
for d, row in enumerate(stats):
    print(d, *row, sep=" | ")
print("totals:", *stats.sum(axis=0))
print("(representative, actual 8-set) pairs admitting a matching using xy:", using_total)
print("of those, pairs forcing xy:", forced_total)
print("minimum number of avoiding matchings when xy can be used:", min_avoiding)
print("first extendable survivor (deletions, state, p(S), p(S-xy endpoints), p(V-S)):",
      first_survivor)
```
