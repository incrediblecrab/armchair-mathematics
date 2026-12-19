```python
from itertools import combinations, product
from collections import Counter, deque
from functools import lru_cache

# C4 x P: a bit selects an edge to subdivide once. Ring bit j is
# edge (j,j+1 mod 4); radial bit j joins the two copies of position j.
# Every base 4-cycle is a ring or a side face. A 5-cycle occurs iff
# exactly one edge of one of these 4-cycles is subdivided.
pal = [sum(1 << i for i in p) for p in combinations(range(5), 2)]
words = list(product(pal, repeat=4))
oid, reps, ids, rings = {}, [], [], []
def orbit(q):
    return tuple(sorted(sum(((x >> c) & 1) << j for j, x in enumerate(q))
                        for c in range(5)))
for q in words:
    key = orbit(q)
    if key not in oid:
        oid[key] = len(reps)
        reps.append(q)
        rings.append(sum((bool(q[j] & q[(j+1) % 4]) << j) for j in range(4)))
    ids.append(oid[key])

# Endpoints of a length-1 edge must be disjoint; endpoints of a
# length-2 path must overlap (their union must leave two free colors).
ringbits = [0]*16
for i, m in enumerate(rings):
    ringbits[m] |= 1 << i
T = [[0]*len(reps) for _ in range(16)]
for i, (a,b,c,d) in enumerate(reps):
    for (w,x,y,z), h in zip(words, ids):
        v = (int(bool(a&w)) + 2*bool(b&x) + 4*bool(c&y) + 8*bool(d&z))
        T[v][i] |= 1 << h
@lru_cache(maxsize=65536)
def step(s, v):
    t = 0
    while s:
        b = s & -s
        t |= T[v][b.bit_length()-1]
        s ^= b
    return t

def side_ok(m,n,v):
    return all(((m>>j)&1) + ((n>>j)&1) + ((v>>j)&1) + ((v>>((j+1)%4))&1) != 1
               for j in range(4))
moves = {m: [(v,n) for v in range(16) for n in range(16)
             if n.bit_count() != 1 and side_ok(m,n,v)] for m in range(16)}

# Three orbits of intact square palettes: alternating, split 0/2,
# split 1/3. Each gives an exact seven-mask law by sampling one color.
sq = sorted((i for i in range(len(reps)) if rings[i] == 0),
            key=lambda i: (reps[i][1]!=reps[i][3], reps[i][0]!=reps[i][2]))
assert len(sq) == 3
initial = tuple(1 << i for i in sq)
# For each input orbit propagate all possible output orbits. It suffices
# to keep inclusion-minimal triples per current ring: every continuation
# is monotone, so discarding a superset cannot hide a bad cylinder.
def sub(a,b):
    return all(x & ~y == 0 for x,y in zip(a,b))
mins = {m:{} for m in range(16)}
mins[0][initial] = ()
todo = deque([(0,initial)])
expanded = 0
while todo:
    m,s = todo.popleft()
    if s not in mins[m]:
        continue
    path = mins[m][s]
    expanded += 1
    for v,n in moves[m]:
        t = tuple(step(x,v) & ringbits[n] for x in s)
        f = mins[n]
        if any(sub(u,t) for u in f):
            continue
        for u in [u for u in f if sub(t,u)]:
            del f[u]
        f[t] = path + ((v,n),)
        todo.append((n,t))

# Independently verify the induction invariant on its final antichains.
checks = 0
for m, f in mins.items():
    for s in f:
        for v,n in moves[m]:
            t = tuple(step(x,v) & ringbits[n] for x in s)
            assert any(sub(u,t) for u in mins[n])
            checks += 1
print("palette orbits:", len(reps), "intact square orbit IDs:", sq)
print("expanded, final invariant sizes by mask, verified transitions:",
      expanded, [len(mins[m]) for m in range(16)], checks)
for s,path in sorted(mins[0].items()):
    rows = tuple(sum((1<<j) for j,i in enumerate(sq) if x & (1<<i)) for x in s)
    print("minimal intact-port relation (row bitsets), attaining (radial,next-ring) word:",
          rows, path)
for i in sq:
    q = reps[i]
    counts = Counter(sum(((p>>c)&1)<<j for j,p in enumerate(q)) for c in range(5))
    print("square law numerator, masks [0,1,2,4,8,5,10]:",
          [counts[m] for m in (0,1,2,4,8,5,10)])
```
