```python
from functools import lru_cache
from collections import Counter
import time

n = 29
points = [0, 1, 2, 3, 4, 10, 11, 12, 13, 14]
D = sum(1 << p for p in points)

def span(gs):
    out = [0]
    for g in gs:
        out += [x ^ g for x in out]
    return out

def core(S, gs):
    # The result consists of exactly the full cosets of span(gs) in S.
    for g in gs:
        S = {x for x in S if (x ^ g) in S}
        if not S:
            break
    return S

hosts, gens, pivots, spaces = [], [], [], []
U = set()
for t in range(n):
    p = [(v + t) % n for v in points]
    hosts.append(sum(1 << v for v in p))
    U.update(span([1 << v for v in p]))
    for e in range(2):
        pairs = [(p[(2*j+e) % 10], p[(2*j+e+1) % 10]) for j in range(5)]
        gs = [(1 << a) | (1 << b) for a, b in pairs]
        gens.append(gs)
        pivots.append(sum(1 << max(a, b) for a, b in pairs))
        spaces.append(span(gs))

K = [core(U, gs) for gs in gens]
assert all(len(S) % 32 == 0 for S in K)
print("host-union words:", len(U), "directions:", len(K),
      "full cosets in U by base matching:", [len(K[e]) // 32 for e in range(2)],
      "full cosets over all directions:", sum(map(len, K)) // 32, flush=True)

@lru_cache(None)
def sum_core(i, j):
    return core(K[i], gens[j])

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length() - 1
        m ^= b

def certify(root, singleton, blocks):
    words = set(spaces[root]) | {singleton}
    for i, a in blocks:
        words.update(a ^ v for v in spaces[i])
    assert len(words) == 1025
    L = sorted(words)
    assert all((x ^ y) in U for j, x in enumerate(L) for y in L[:j+1])
    for j in range(n):
        b = 1 << j
        words = {x ^ b if x & b and (x ^ b) not in words else x for x in words}
    assert len(words) == 1025
    assert all((x ^ (1 << j)) in words for x in words for j in bits(x))
    maximal = sorted(x for x in words
                     if not any((x | (1 << j)) in words
                                for j in range(n) if not x & (1 << j)))
    shifts = []
    for j, x in enumerate(maximal):
        shifts.append([next(t for t, h in enumerate(hosts) if not ((x | y) & ~h))
                       for y in maximal[:j+1]])
    print("WIN: n=29, B=complement of", points,
          "\n(direction=2*t+e, offset) blocks:", [(root, 0)] + blocks,
          "\nsingleton:", singleton, "\ncompressed size:", len(words),
          "\nmaximal omissions as integer bitmasks:", maximal,
          "\nlower-triangular witnessing shifts in that order:", shifts, flush=True)

def search(root):
    # Global XOR normalizes one block through zero. A cyclic shift moves
    # its supporting host to D, leaving just the two choices of root.
    ids = {x: j for j, x in enumerate(sorted(K[root]))}
    rootmask = sum(1 << ids[x] for x in spaces[root])
    blocks, masks, outside = [], [], 0
    for i in range(len(gens)):
        for a in sorted(x for x in sum_core(root, i) if not x & pivots[i]):
            m = sum(1 << ids[a ^ v] for v in spaces[i])
            if m & rootmask:
                continue
            if (a | hosts[i // 2]) & ~D:
                outside |= 1 << len(blocks)
            blocks.append((i, a))
            masks.append(m)

    M = len(blocks)
    adj = [0] * M
    for j, (i, a) in enumerate(blocks):
        for k in range(j):
            h, b = blocks[k]
            if not (masks[j] & masks[k]) and (a ^ b) in sum_core(min(i,h), max(i,h)):
                adj[j] |= 1 << k
                adj[k] |= 1 << j

    # XOR by any member of the root preserves the root. Thus one
    # pivot-zero singleton per root coset is exhaustive; skip the root.
    singles = sorted(x for x in K[root] if x and not x & pivots[root])
    print("root", root, "compatible disjoint blocks", M, "outside blocks",
          outside.bit_count(), "edges", sum(x.bit_count() for x in adj) // 2,
          "singleton orbits", len(singles), flush=True)
    stats = Counter()
    start = time.monotonic()

    def clique(P, need):
        stats["nodes"] += 1
        if P.bit_count() < need:
            stats["count_prunes"] += 1
            return None
        if need == 1:
            return [(P & -P).bit_length() - 1]
        union = 0
        for j in bits(P):
            union |= masks[j]
        if union.bit_count() < 32 * need:
            stats["volume_prunes"] += 1
            return None

        # A clique uses at most one vertex of each independent color class.
        left, color, order = P, 0, []
        while left:
            color += 1
            q = left
            while q:
                bit = q & -q
                j = bit.bit_length() - 1
                left ^= bit
                q = (q ^ bit) & ~adj[j]
                order.append((j, color))
        for j, bound in reversed(order):
            if bound < need:
                stats["color_prunes"] += 1
                break
            P ^= 1 << j
            tail = clique(P & adj[j], need - 1)
            if tail is not None:
                return [j] + tail
        return None

    for s in singles:
        sm = 1 << ids[s]
        P = sum(1 << j for j, (i, a) in enumerate(blocks)
                if not masks[j] & sm and (s ^ a) in K[i])
        if s & ~D:
            answer = clique(P, 31)
        else:
            # If the singleton is in the host cube, a win must use a block
            # leaving it: 1025 distinct words cannot all lie in 2^D.
            answer = None
            for j in bits(P & outside):
                P ^= 1 << j
                tail = clique(P & adj[j], 30)
                if tail is not None:
                    answer = [j] + tail
                    break
        if answer is not None:
            certify(root, s, [blocks[j] for j in answer])
            return True
        stats["singleton_orbits_excluded"] += 1
    print("root", root, "exhausted:", dict(stats),
          "search seconds", round(time.monotonic() - start, 2), flush=True)
    return False

if not any(search(e) for e in range(2)):
    reps = [x for x in U if not x & ~D and not x & pivots[0]]
    canonical = {a ^ v for a in reps for v in spaces[0]}
    assert len(reps) == 32 and canonical == {x for x in U if not x & ~D}
    print("NO PACKING OF 1025. Exact restricted optimum:", len(canonical),
          "= 32 disjoint ordinary blocks in the host cube; density 2^-19.")
```
