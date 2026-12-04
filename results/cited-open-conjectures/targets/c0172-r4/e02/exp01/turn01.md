```python
from collections import Counter, defaultdict
from functools import lru_cache, reduce
from itertools import permutations, product
from operator import or_
from time import monotonic

start = monotonic()
colors = range(4)
bit = [1 << x for x in colors]
pc = int.bit_count

# Canonicalize the entire joint state under one simultaneous color permutation.
perms = list(permutations(colors))
pm = [[sum(bit[p[x]] for x in colors if s & bit[x]) for s in range(16)]
      for p in perms]
orbit = {}
reps = []
members = []
for a, b, A, B in product(colors, colors, range(16), range(16)):
    s = (a, b, A, B)
    if not (A & bit[b] and B & bit[a]) or s in orbit:
        continue
    group = sorted({(p[a], p[b], q[A], q[B]) for p, q in zip(perms, pm)})
    i = len(reps)
    reps.append(group[0])
    members.append(group)
    orbit.update((t, i) for t in group)
N = len(reps)
print("Joint-state orbits and labeled states:", N, len(orbit), flush=True)

# Modes: unmarked with threshold 2, unmarked with threshold 3, marked.
T = [[[0] * N for _ in reps] for _ in range(3)]
for i, (a, c, A, C) in enumerate(reps):
    for j, group in enumerate(members):
        for c1, b, D, B in group:
            if c != c1:
                continue
            U = C | D
            X, Y = A | bit[b], B | bit[a]
            out = 1 << orbit[a, b, X, Y]
            if pc(U) >= 2:
                T[0][i][j] |= out
            if pc(U) >= 3:
                T[1][i][j] |= out
            if len({a, b, c}) == 3:
                for z in bit:
                    if pc(U | z) >= 3:
                        T[2][i][j] |= 1 << orbit[a, b, X | z, Y | z]

@lru_cache(maxsize=32000)
def indices(s):
    v = []
    while s:
        b = s & -s
        v.append(b.bit_length() - 1)
        s ^= b
    return tuple(v)

@lru_cache(maxsize=10000)
def right_columns(mode, s):
    js = indices(s)
    return tuple(reduce(or_, map(row.__getitem__, js), 0) for row in T[mode])

def join(L, R, mark):
    da, dc, l = L
    dd, db, r = R
    mode = 2 if mark else int(dc + dd >= 3)
    col = right_columns(mode, r)
    out = reduce(or_, map(col.__getitem__, indices(l)), 0)
    return min(3, da + 1 + mark), min(3, db + 1 + mark), out

accept = {(i, j): sum(1 << k for k, (_, _, A, B) in enumerate(reps)
                       if pc(A) >= i and pc(B) >= j)
          for i, j in product(range(1, 4), repeat=2)}
base = (1, 1, sum(1 << k for k in {orbit[a, b, bit[b], bit[a]]
                                    for a, b in product(colors, repeat=2)}))
origin = {base: None}

def evaluate(tree):
    if tree is None:
        return base
    m, l, r = tree
    return join(evaluate(l), evaluate(r), m)

# Independent open-neighborhood check of the full profile, not just acceptance.
def brute(tree):
    adj = [set(), set()]
    def vertex():
        adj.append(set())
        return len(adj) - 1
    def edge(a, b):
        adj[a].add(b)
        adj[b].add(a)
    def build(t, a, b):
        edge(a, b)
        if t is not None:
            m, l, r = t
            c = vertex()
            build(l, a, c)
            build(r, c, b)
            if m:
                z = vertex()
                for v in (a, b, c):
                    edge(v, z)
    build(tree, 0, 1)
    profile = 0
    for tail in product(colors, repeat=len(adj)-1):
        f = (0,) + tail
        masks = [reduce(or_, (bit[f[w]] for w in nbr), 0) for nbr in adj]
        if all(pc(masks[v]) >= min(3, len(adj[v])) for v in range(2, len(adj))):
            profile |= 1 << orbit[f[0], f[1], masks[0], masks[1]]
    return min(3, len(adj[0])), min(3, len(adj[1])), profile

trees = [[None]]
for n in range(1, 4):
    trees.append([(m, l, r) for k in range(n) for l in trees[k]
                  for r in trees[n-1-k] for m in (0, 1)])
for level in trees:
    for t in level:
        assert brute(t) == evaluate(t), t
print("Brute-verified rooted marked construction trees:", list(map(len, trees)), flush=True)

def register(p, l, r, m):
    if p not in origin:
        origin[p] = (m, l, r)
        if not (p[2] & accept[p[:2]]):
            ids, grammar = {}, []
            def encode(q):
                if q not in ids:
                    rule = origin[q]
                    rhs = None if rule is None else (rule[0], encode(rule[1]), encode(rule[2]))
                    ids[q] = len(grammar)
                    grammar.append(rhs)
                return ids[q]
            root = encode(p)
            print("ZERO ACCEPTING STATES: grammar (mark,left,right), None=edge;",
                  "root", root, "rules", grammar, "profile", p, flush=True)
            raise SystemExit

def stats(P):
    return {d: (len(Q), min(pc(p[2] & accept[d]) for p in Q))
            for d, Q in sorted(group_by_degree(P).items())}

def group_by_degree(P):
    groups = defaultdict(list)
    for p in P:
        groups[p[:2]].append(p)
    return groups

# First seek a smaller universal certificate without modifying any profile:
# joins are monotone in exact state-set inclusion at fixed capped degrees.
M = {base}
done = set()
generation = 0
while monotonic() - start < 70:
    old = sorted(M)
    groups = group_by_degree(old)
    interrupted = False
    for l in old:
        for r in old:
            if (l, r) in done:
                continue
            if monotonic() - start > 70:
                interrupted = True
                break
            done.add((l, r))
            for m in (0, 1):
                p = join(l, r, m)
                register(p, l, r, m)
                g = groups[p[:2]]
                s = p[2]
                if not any((q[2] & s) == q[2] for q in g):
                    g[:] = [q for q in g if (q[2] & s) != s]
                    g.append(p)
        if interrupted:
            break
    new = {p for g in groups.values() for p in g}
    generation += 1
    print("Inclusion-minimal round", generation, "profiles", len(new),
          "cumulative ordered pairs", len(done), flush=True)
    if interrupted:
        print("Minimal closure incomplete", flush=True)
        break
    if M == new:
        print("MINIMAL CERTIFICATE CLOSED:", stats(M), flush=True)
        if len(M) <= 100:
            print("Certificate (left degree,right degree,orbit mask):", sorted(M), flush=True)
        break
    M = new

# Independently attempt literal closure of all attainable full profiles.
P = [base]
seen = {base}
i = pairs = 0
height, end_of_height = 0, 1
while i < len(P):
    if monotonic() - start > 260 or len(P) > 40000:
        break
    x = P[i]
    for j in range(i + 1):
        y = P[j]
        for l, r in (((x, y),) if i == j else ((x, y), (y, x))):
            pairs += 1
            for m in (0, 1):
                p = join(l, r, m)
                register(p, l, r, m)
                if p not in seen:
                    seen.add(p)
                    P.append(p)
    i += 1
    if i == end_of_height:
        height += 1
        end_of_height = len(P)
        print("Full profiles through height", height, ":", len(P), flush=True)
print("FULL CLOSURE" if i == len(P) else "FULL SEARCH BOUNDED",
      "profiles", len(P), "processed", i, "ordered pairs", pairs,
      "joins", 2*pairs, "by degrees (profiles,min accepting orbits)", stats(P),
      "elapsed", round(monotonic()-start, 2), flush=True)
```
