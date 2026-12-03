```python
from collections import Counter

BOUNDS = (18, 24, 30)
JLONG = "01013"  # s0 s1 s0 s1 s3, products act rightmost first

def simple(a, s, scale):
    x, y, z = a
    return ((scale-x, y, z), (y, x, z), (x, z, y), (x, y, -z))[s]

def bits(mask):
    while mask:
        b = mask & -mask
        yield b.bit_length()-1
        mask ^= b

# P records 2v at the vertex; A records 8v at an interior alcove marker.
# BFS gives shortest words on the vertex orbit, hence the minimal lifts.
P = [(1, 1, 0)]
A = [(5, 6, -1)]  # JLONG applied to the base marker (3,2,1)
idx = {P[0]: 0}
rank = [0]
word = [""]
parent = [None]
for i, p in enumerate(P):
    if rank[i] + 5 == max(BOUNDS):
        continue
    for s in range(4):
        q = simple(p, s, 2)
        if q not in idx:
            idx[q] = len(P)
            P.append(q)
            A.append(simple(A[i], s, 8))
            rank.append(rank[i]+1)
            word.append(str(s)+word[i])
            parent.append((i, s))

n = len(P)
level = [0]*(max(rank)+1)
for i, h in enumerate(rank):
    level[h] |= 1 << i

# Project every subword. The omitted JLONG suffix fixes the base vertex.
ideal = [1]
covers = [0]
for i in range(1, n):
    j, s = parent[i]
    I = ideal[j]
    for k in bits(ideal[j]):
        I |= 1 << idx[simple(P[k], s, 2)]
    ideal.append(I)
    C = I & level[rank[i]-1]
    covers.append(C)
    check = 1 << i
    for k in bits(C):
        check |= ideal[k]
    assert check == I

# A mirror has label (i,j,s,c): in doubled coordinates its reflection
# sends u_i to s*u_j+c, u_j to s*u_i-s*c; for i=j, u_i to c-u_i.
# In both cases c must be even. Distinct endpoints determine the mirror.
def mirror(u, v):
    diff = [i for i in range(3) if u[i] != v[i]]
    if len(diff) == 1:
        i = diff[0]
        c = v[i]+u[i]
        if c % 2 == 0:
            return i, i, -1, c
    elif len(diff) == 2:
        i, j = diff
        for s in (1, -1):
            c = v[i]-s*u[j]
            if c % 2 == 0 and v[j] == s*(u[i]-c):
                return i, j, s, c
    return None

def reflect(a, label, factor):
    i, j, s, c = label
    b = list(a)
    if i == j:
        b[i] = factor*c-a[i]
    else:
        b[i] = s*a[j]+factor*c
        b[j] = s*(a[i]-factor*c)
    return tuple(b)

adj = [0]*n
up = [0]*n
literal = [0]*n
moved = [0]*n
integral = [next(j for j in range(3) if p[j] % 2 == 0) for p in P]
for i, u in enumerate(P):
    for j in range(i+1, n):
        r = mirror(u, P[j])
        if r is None:
            continue
        assert reflect(u, r, 1) == P[j]
        assert rank[i] < rank[j] and ideal[j] & (1 << i)
        b = 1 << j
        adj[i] |= b
        adj[j] |= 1 << i
        up[i] |= b
        if reflect(A[i], r, 4) == A[j]:
            literal[i] |= b
        if integral[i] != integral[j]:
            moved[i] |= b
for i in range(n):
    assert (adj[i] & ideal[i]).bit_count() == rank[i]
    assert not (covers[i] & ~adj[i])

stats = Counter()
hist = Counter()
failure = first = interesting = None
best = None

def degree(x, t):
    return 5 + (adj[x] & ideal[t]).bit_count()

for t, I in enumerate(ideal):
    L = rank[t]+5
    positive = 0
    for i in bits(I):
        d = degree(i, t)
        assert d >= L
        if d > L:
            positive |= 1 << i
    zero = I ^ positive

    # Propagate witnesses through covers, independently of direct edges.
    closure = positive
    for h in range(rank[t], 0, -1):
        for i in bits(closure & level[h]):
            closure |= covers[i]
    needed = zero & closure
    stats.update(tops=1, pairs=I.bit_count(), zeros=zero.bit_count(),
                 need=needed.bit_count())
    for i in bits(needed):
        U = positive & up[i]
        H = U & literal[i]
        M = U & moved[i]
        miss = U ^ H
        hist[H.bit_count()] += 1
        stats.update(move_hit=(M & H).bit_count(),
                     move_miss=(M & miss).bit_count(),
                     stay_hit=(H & ~M).bit_count(),
                     stay_miss=(miss & ~M).bit_count(),
                     all_move=int(bool(U) and U == M),
                     no_positive_quotient=int(not U),
                     failures=int(not H))
        if first is None:
            first = (i, t)
        if not H and failure is None:
            failure = (i, t)
        score = (bool(M & miss), bool(miss), bool(U) and U == M,
                 -H.bit_count(), -L)
        if best is None or score > best:
            best, interesting = score, (i, t)

    if L in BOUNDS and (t+1 == n or rank[t+1] != rank[t]):
        cols = ("tops","pairs","zeros","need","move_hit","move_miss",
                "stay_hit","stay_miss","all_move","no_positive_quotient","failures")
        print("bound", L, {k:stats[k] for k in cols},
              "literal_detector_hist", dict(sorted(hist.items())), flush=True)

def describe(i, t):
    return (P[i], word[i]+JLONG, rank[i]+5, degree(i,t))

seen = set()
for title, case in (("first failure", failure), ("strongest lift-filter example", interesting),
                    ("first interval needing detection", first)):
    if case is None or case in seen:
        continue
    seen.add(case)
    x, t = case
    L = rank[t]+5
    witnesses = [z for z in bits(ideal[t])
                 if ideal[z] & (1 << x) and degree(z,t) > L]
    z = min(witnesses, key=lambda j: (bool(up[x] & (1 << j)), rank[j], j))
    print(title, "(doubled vertex, maximal reduced word, length, full degree)")
    print("w", describe(t,t), "x", describe(x,t), "z", describe(z,t))
    print("ALL literal maximal upward neighbors:",
          [describe(j,t) for j in bits(ideal[t] & literal[x])])
    print("positive upward quotient edges (target, mirror, integral moves, literal):",
          [(describe(j,t), mirror(P[x],P[j]), integral[x] != integral[j],
            bool(literal[x] & (1 << j)))
           for j in bits(ideal[t] & up[x]) if degree(j,t) > L])
```
