```python
from itertools import product, permutations, combinations
from functools import lru_cache
from collections import defaultdict, Counter

# Height 3. A staircase is a monotone walk (0,0) -> (2,2).
# Its four steps attach four triangles; independently stack any subset.
H = 3
L, R = (0, 1, 2), (3, 4, 5)
vd = (1, 2, 1)
ps = list(permutations(range(4)))
pm = [[sum(1 << p[i] for i in range(4) if (m >> i) & 1)
       for m in range(16)] for p in ps]

@lru_cache(None)
def assignments(n):
    if n == 0:
        return [()]
    return [t + (x,) for t in assignments(n-1)
            for x in range(min(4, max(t, default=-1) + 2))]

@lru_cache(None)
def orient(c):
    images = [tuple(p[x] for x in c) for p in ps]
    z = min(images)
    return z, tuple(i for i, t in enumerate(images) if t == z)

@lru_cache(None)
def profile(c, m, d):
    z, perms = orient(c)
    return z, min(tuple(pm[p][x] for x in m) for p in perms), d

def patches(n, faces, sides, extra=()):
    # Return the exact relation for EVERY choice of stacked faces.
    adj = [set() for _ in range(n)]
    for a, b in list(extra) + [e for f in faces for e in combinations(f, 2)]:
        adj[a].add(b)
        adj[b].add(a)
    for s in sides:
        assert all(b in adj[a] for a, b in zip(s, s[1:]))
    inside = set(range(n)).difference(*sides)
    ans = [set() for _ in range(1 << len(faces))]
    for c in assignments(n):
        base = [sum(1 << k for k in {c[u] for u in row}) for row in adj]
        miss = [15 ^ ((1 << c[a]) | (1 << c[b]) | (1 << c[e]))
                for a, b, e in faces]
        legal = sum(1 << i for i, k in enumerate(miss) if k.bit_count() == 1)
        w = legal
        while True:
            m = base.copy()
            deg = list(map(len, adj))
            for i, f in enumerate(faces):
                if (w >> i) & 1:
                    # Each corner now sees the other two corners and the
                    # missing fourth color. No other old vertex sees this guard.
                    for v in f:
                        m[v] |= miss[i]
                        deg[v] += 1
            if all(m[v].bit_count() >= min(3, deg[v]) for v in inside):
                ans[w].add(tuple(profile(
                    tuple(c[v] for v in s),
                    tuple(15 if m[v].bit_count() >= 3 else m[v] for v in s),
                    tuple(min(3-vd[j], deg[v]-vd[j]) for j, v in enumerate(s)))
                    for s in sides))
            if not w:
                break
            w = (w-1) & legal
    return ans

caps = {}
def caps_from(name, n, faces, side=L, extra=()):
    for w, rel in enumerate(patches(n, faces, (side,), extra)):
        caps[name, w] = {a for a, in rel}

caps_from("open", 3, [], extra=[(0,1),(1,2)])
caps_from("triangle", 3, [(0,1,2)])
caps_from("fan", 4, [(0,1,3),(1,2,3)])
caps_from("wheel", 5, [(i,(i+1)%4,4) for i in range(4)])
octfaces = list(product((0,3), (1,4), (2,5)))
caps_from("oct-face", 6, [f for f in octfaces if f != (0,1,2)])
# Removing edge 01 leaves the boundary cycle 0,2,1,5.
of = [f for f in octfaces if not (0 in f and 1 in f)]
caps_from("oct-edge-A", 6, of, (0,2,1))
caps_from("oct-edge-B", 6, of, (2,1,5))

tiles = {}
for seq in sorted(set(permutations("LLRR"))):
    i = j = 0
    f = []
    for ch in seq:
        f.append((i, 3+j, i+1 if ch == "L" else 4+j))
        i += ch == "L"
        j += ch == "R"
    for w, rel in enumerate(patches(6, f, (L,R))):
        tiles["".join(seq), w] = rel

P = sorted(set.union(*caps.values()) |
           {s for rel in tiles.values() for ab in rel for s in ab})
idx = {s:i for i,s in enumerate(P)}
def bits(states):
    return sum(1 << idx[s] for s in states)
def inds(x):
    while x:
        b = x & -x
        yield b.bit_length()-1
        x ^= b
def apply(rows, x):
    y = 0
    for i in inds(x):
        y |= rows[i]
    return y
groups = defaultdict(list)
for j,(c,m,d) in enumerate(P):
    groups[c].append(j)
joins = []
for c,m,d in P:
    b = 0
    for j in groups[c]:
        _, k, e = P[j]
        q = tuple(min(3, v+a+t) for v,a,t in zip(vd,d,e))
        if any(all((a | pm[p][t]).bit_count() >= u for a,t,u in zip(m,k,q))
               for p in orient(c)[1]):
            b |= 1 << j
    joins.append(b)

T = {}
for tile, rel in tiles.items():
    rows = [0]*len(P)
    for a,b in rel:
        rows[idx[a]] |= 1 << idx[b]
    T[tile] = tuple(apply(rows, x) for x in joins)
cb = {k:bits(s) for k,s in caps.items()}
acc = {k:sum(1 << i for i,x in enumerate(joins) if x & b) for k,b in cb.items()}
# Remove identical vectors/operators, retaining one named representative.
cb1 = {x:k for k,x in cb.items()}
acc1 = {x:k for k,x in acc.items()}
ops = {r:k for k,r in T.items()}
print("cap family: (instances, distinct cap vectors, min/max profile count)")
for name in dict.fromkeys(k for k,w in caps):
    v = [x for (k,w),x in cb.items() if k == name]
    print(name, (len(v),len(set(v)),min(x.bit_count() for x in v),
                 max(x.bit_count() for x in v)))
print("cap instances, ordered pairs, distinct starts/accepts, half-profiles:",
      len(cb),len(cb)**2,len(cb1),len(acc1),len(P))
print("panels, distinct operators, min/max orbit pairs:",
      len(T),len(ops),min(map(len,tiles.values())),max(map(len,tiles.values())),flush=True)

def check(x, origin):
    for a,k in acc1.items():
        if not x & a:
            print("DISJOINT: left cap / panel word", origin, "right cap", k,
                  "forward size", x.bit_count(), "accept size", a.bit_count(),flush=True)
            raise SystemExit
def minimal(D):
    out = {}
    for x in sorted(D, key=int.bit_count):
        if not any((y & x) == y for y in out):
            out[x] = D[x]
    return out

first = {}
for start, cap in cb1.items():
    for rows,tile in ops.items():
        x = apply(rows,start)
        if x not in first:
            first[x] = (cap,(tile,))
            check(x,first[x])
pool = minimal(first)
print("length one: distinct reachable sets / minimal sets",len(first),len(pool),flush=True)
for step in range(2,17):
    D = dict(pool)
    for s,(cap,word) in pool.items():
        for rows,tile in ops.items():
            x = apply(rows,s)
            if x not in D:
                D[x] = (cap,word+(tile,))
                check(x,D[x])
    new = minimal(D)
    print("depth, antichain, min forward, min accepted intersection:",
          step,len(new),min(x.bit_count() for x in new),
          min((x & a).bit_count() for x in new for a in acc1),flush=True)
    if new.keys() == pool.keys():
        assert all(any(s & x == s for s in pool) for x in first)
        assert all(any(s & x == s for s in pool) for x in D)
        print("INDUCTIVE CLOSURE: all nonempty staircase words and ordered cap pairs")
        break
    pool = new
```
