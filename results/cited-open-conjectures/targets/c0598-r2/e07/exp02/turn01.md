```python
from collections import Counter
from itertools import combinations, combinations_with_replacement, permutations
from hashlib import sha256
import numpy as np

# Vertex 10*j + 5*(s-1) + i is (j,i,s). Bit 6*(s-1)+3*(t-1)+d
# controls cyclic distance d. The twist swaps the ground labels of the pair.
pairs = [frozenset(((i-s) % 5, (i+s) % 5))
         for s in (1, 2) for i in range(5)]
room = [sum(1 << v for v, q in enumerate(pairs) if p.isdisjoint(q))
        for p in pairs]
swap = (1, 0, 2, 3, 4)
tw = [pairs.index(frozenset(swap[a] for a in p)) for p in pairs]
assert len(set(pairs)) == 10 and all(a.bit_count() == 3 for a in room)
assert all(((room[u] >> v) & 1) == ((room[tw[u]] >> tw[v]) & 1)
           for u in range(10) for v in range(10))

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length() - 1
        m ^= b

edges = [[[] for _ in range(12)] for _ in range(2)]
for twist in range(2):
    for j in range(3):
        for u in range(10):
            for v in range(10):
                delta = abs(u % 5 - v % 5)
                b = 6*(u//5) + 3*(v//5) + min(delta, 5-delta)
                w = tw[v] if twist and j == 2 else v
                edges[twist][b].append((10*j + u, 10*((j+1) % 3) + w))

def graph(mask, twist):
    A = [x << (10*j) for j in range(3) for x in room]
    for b in bits(mask):
        for u, v in edges[twist][b]:
            A[u] |= 1 << v
            A[v] |= 1 << u
    return A

def connected(A):
    seen = todo = 1
    while todo:
        b = todo & -todo
        todo ^= b
        new = A[b.bit_length()-1] & ~seen
        todo |= new
        seen |= new
    return seen == (1 << len(A))-1

def is_path(A, p):
    return len(set(p)) == len(p) and all(
        bool(A[u] & (1 << p[j])) == (j == i+1)
        for i, u in enumerate(p) for j in range(i+1, len(p)))

def find_p6(A, allowed):
    def extend(v, free, left):
        cand = A[v] & free
        if cand and left == 1:
            return (v, (cand & -cand).bit_length()-1)
        # Later vertices cannot equal or see v; the immediate successor can.
        rest = free & ~(A[v] | (1 << v))
        for w in bits(cand):
            tail = extend(w, rest, left-1)
            if tail is not None:
                return (v,) + tail
        return None
    for v in bits(allowed):
        p = extend(v, allowed ^ (1 << v), 5)
        if p is not None:
            assert is_path(A, p)
            return p
    return None

assert find_p6(room, 1023) is None
p5 = [(p, sum(1 << u for u in p)) for p in permutations(range(10), 5)
      if is_path(room, p)]
extension = [next((p for p, m in p5 if (S & m) == 1 << p[0]), None)
             for S in range(1024)]

def local_obstruction(A):
    for j in (0, 1):
        for u in range(10*(1-j), 10*(1-j)+10):
            p = extension[(A[u] >> (10*j)) & 1023]
            if p is not None:
                q = (u,) + tuple(10*j + v for v in p)
                assert is_path(A, q)
                return "two rooms: 5+1", q
    p = find_p6(A, (1 << 20)-1)
    return ("two rooms: other", p) if p is not None else (None, None)

def dominators(A):
    full = (1 << len(A))-1
    N = [a | (1 << u) for u, a in enumerate(A)]
    for k in (1, 2, 3):
        for C in combinations(range(len(A)), k):
            covered = 0
            for u in C:
                covered |= N[u]
            if covered == full:
                return C
    return None

def game(A, k):
    # E[C] is a robber-vertex bitset at the start of the cops' turn.
    # Ordered cop tuples include repetitions. Intersecting one coordinate
    # at a time quantifies over the full Cartesian product of cop moves.
    n = len(A)
    full = (1 << n)-1
    N = [a | (1 << u) for u, a in enumerate(A)]
    moves = [list(bits(a)) for a in N]
    safe = np.full((n,)*k, full, dtype=np.uint32)
    for axis in range(k):
        shape = [1]*k
        shape[axis] = n
        safe &= np.array([full ^ a for a in N], np.uint32).reshape(shape)
    tables = []
    for offset in range(0, n, 10):
        T = [0]*(1 << min(10, n-offset))
        for m in range(1, len(T)):
            b = m & -m
            T[m] = T[m ^ b] | N[offset + b.bit_length()-1]
        tables.append(np.array(T, dtype=np.uint32))

    E = safe.copy()
    turns, best = 1, None
    while True:
        if best is None and np.any(E == 0):
            best = turns
        reply = np.zeros_like(E)
        for j, T in enumerate(tables):
            reply |= T[(E >> (10*j)) & (len(T)-1)]
        for axis in range(k):
            Z = np.moveaxis(reply, axis, 0)
            out = np.empty_like(Z)
            for u in range(n):
                out[u] = np.bitwise_and.reduce(Z[moves[u]], axis=0)
            reply = np.moveaxis(out, 0, axis)
        nxt = safe & reply
        assert np.all((nxt & E) == nxt)
        if np.array_equal(nxt, E):
            break
        E = nxt
        turns += 1
    masks = [int(E[C]) for C in combinations_with_replacement(range(n), k)]
    if any(masks):
        assert all(masks) and best is None
        digest = sha256(np.asarray(masks, dtype="<u4").tobytes()).hexdigest()
        return None, (sum(x.bit_count() for x in masks),
                      min(x.bit_count() for x in masks), digest)
    assert best is not None
    return best, None

assert game(room, 2)[0] is None and game(room, 3)[0] == 1
stats = [Counter(), Counter()]
examples = [{}, {}]
pf = [[], []]
games = [[], []]
for mask in range(4096):
    aligned = graph(mask, 0)
    local, p = local_obstruction(aligned)
    for twist in (0, 1):
        A = graph(mask, 1) if twist else aligned
        if not connected(A):
            key, witness = "disconnected", None
        elif local is not None:
            # Rooms 0 and 1 are unchanged. Every individual interface,
            # including the twisted one, is isomorphic to this two-room graph.
            key, witness = local, p
        else:
            q = find_p6(A, (1 << 30)-1)
            if q is not None:
                assert len({u//10 for u in q}) == 3
                key, witness = "three rooms only", q
            else:
                pf[twist].append(mask)
                C = dominators(A)
                if C is not None:
                    key, witness = f"P6-free: domination number {len(C)}", C
                else:
                    best, cert = game(A, 3)
                    games[twist].append((mask, best, cert))
                    key = "P6-free: game win" if best is not None else "COUNTEREXAMPLE"
                    witness = (best, cert)
                    if cert is not None:
                        print("CANDIDATE mask, twist, fixed-point certificate:",
                              mask, twist, cert, flush=True)
        stats[twist][key] += 1
        examples[twist].setdefault(key, (mask, witness))

for t, label in enumerate(("aligned", "twisted")):
    assert sum(stats[t].values()) == 4096
    print(label, "counts:", dict(stats[t]))
    print(label, "first mask and witness per category:", examples[t])
    print(label, "connected P6-free masks:", len(pf[t]),
          pf[t] if len(pf[t]) <= 60 else "by bit count: " + str(dict(Counter(m.bit_count() for m in pf[t]))))
    print(label, "nondominating game results (mask, optimal capture turns, evasion certificate):", games[t])
print("P6-free in both:", len(set(pf[0]) & set(pf[1])))
```
