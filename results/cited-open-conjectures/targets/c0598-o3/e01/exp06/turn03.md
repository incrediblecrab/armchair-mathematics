```python
from itertools import combinations
from random import Random
from time import monotonic
import numpy as np

def masks(n, r):
    return [sum(1 << x for x in t) for t in combinations(range(n), r)]

def submasks(A, r):
    return [sum(t) for t in combinations(bits(A), r)]

def bits(A):
    while A:
        b = A & -A
        yield b
        A ^= b

def near(u, v):
    A, X = u
    B, Y = v
    I = A & B
    return A == B or not I or (I.bit_count() == 1 and bool(X & Y & I))

def check_path(P):
    assert len(set(P)) == len(P)
    assert all(near(P[i], P[j]) == (j == i + 1)
               for i, j in combinations(range(len(P)), 2))

# Two symbolic path templates, checked for every mark count through d=16.
# Odd positions are C plus one varying x. Even supports omit the two
# adjacent x's, and either avoid C entirely or meet it at the marked anchor.
for d in range(4, 17):
    C = (1 << (d-1)) - 1
    for s in range(d+1):
        anchor = int(s == d)
        xs = [1 << i for i in range(d-1, 2*d+1-anchor)]
        W = sum(xs)
        P = []
        for i, x in enumerate(xs):
            O = C | x
            P.append((O, O if anchor else sum(list(bits(C))[:s])))
            if i+1 < len(xs):
                E = anchor | (W ^ x ^ xs[i+1])
                P.append((E, sum(list(bits(E))[:s])))
        assert all(A.bit_count() == d and X.bit_count() == s and X & A == X for A, X in P)
        assert len(P) == 2*d + (1 if anchor else 3)
        check_path(P)
print("Templates passed: every 4 <= d <= 16 and 0 <= s <= d", flush=True)

# Finish d=3 endpoints: the earlier P9 survives deleting all marks;
# with full marks two disjoint triples dominate at every n.
check_path([(a,0) for a in (7,56,67,28,35,76,19,100,11)])
assert all(any(near((A,A), (B,B)) for A in (7,56)) for B in masks(9,3))
print("d=3 endpoints: unmarked P9; fully marked domination bound 2", flush=True)

def pack(a):
    return int.from_bytes(np.packbits(a, bitorder="little").tobytes(), "little")

def search_path(N, closed, target, rng, limit):
    vmask = (1 << len(N)) - 1
    best = [0]
    while monotonic() < limit and len(best) < target:
        path = [0]
        budget = 5 * target
        def extend(allowed):
            nonlocal budget, best
            if len(path) > len(best):
                best = path[:]
            if len(best) >= target or budget <= 0:
                return
            budget -= 1
            u = path[-1]
            opts = [b.bit_length()-1 for b in bits(allowed & N[u])]
            allowed &= ~closed[u]
            if len(opts) > 24:
                opts = rng.sample(opts, 24)
            rng.shuffle(opts)
            opts.sort(key=lambda i: (N[i] & allowed).bit_count() * rng.uniform(.25,1.25),
                      reverse=True)
            for i in opts:
                path.append(i)
                extend(allowed)
                path.pop()
                if budget <= 0 or len(best) >= target:
                    break
        extend(vmask ^ 1)
    return best

# For d=5, compress the robber to (inside support, inside marks) on [11].
# Order all q=5 types first so the same bitsets also encode the n=11 graph.
for s in range(6):
    rng = Random(500+s)
    R = [(B,M) for q in range(5,-1,-1) for B in masks(11,q)
         for j in range(max(0,s-(5-q)), min(s,q)+1) for M in submasks(B,j)]
    V = [(B,M) for B,M in R if B.bit_count() == 5]
    B, M = np.array(R, dtype=np.int32).T
    cover = []
    for A,X in V:
        I = A & B
        cover.append(pack((A == B) | (I == 0) | (((I & (I-1)) == 0) & ((X & M) != 0))))
    full = (1 << len(R)) - 1
    best = None
    for _ in range(12):
        todo, picked = full, []
        while todo and (best is None or len(picked) < len(best)):
            gains = [(todo & w).bit_count() for w in cover]
            g = max(gains)
            i = rng.choice([i for i,v in enumerate(gains) if v == g])
            picked.append(i)
            todo &= ~cover[i]
        if not todo and (best is None or len(picked) < len(best)):
            best = picked
    covered = 0
    for i in best:
        covered |= cover[i]
    assert covered == full
    m = (1 << len(V)) - 1
    closed = [v & m for v in cover]
    N = [v ^ (1 << i) for i,v in enumerate(closed)]
    path = search_path(N, closed, len(best)+2, rng, monotonic()+12)
    check_path([V[i] for i in path])
    print("d=5 s=",s,"robber types",len(R),"cops",len(best),"induced path order",len(path),
          "all k excluded",len(path)>=len(best)+2, flush=True)
    print("cop indices",best,"path indices",path,flush=True)
```
