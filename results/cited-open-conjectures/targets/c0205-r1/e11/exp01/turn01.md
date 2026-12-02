```python
from itertools import combinations
from collections import Counter

D = [226,2145,4184,8276,39,27,43,7171,26116,22660,25348,20632,2480,1864,10048]
n = len(D)
V = (1 << n) - 1

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length() - 1
        m ^= b

def deletions(k):
    return [sum(1 << v for v in s)
            for size in range(k) for s in combinations(range(n), size)]

def reverse(rows):
    rev = [0] * n
    for u, row in enumerate(rows):
        for v in bits(row):
            rev[v] |= 1 << u
    return rev

def reachable(rows, root, live):
    seen = todo = 1 << root
    while todo:
        b = todo & -todo
        new = rows[b.bit_length()-1] & live & ~seen
        todo = (todo ^ b) | new
        seen |= new
    return seen

def strong(rows, rev, T):
    live = V ^ T
    root = (live & -live).bit_length() - 1
    return all(reachable(r, root, live) == live for r in (rows, rev))

def remove(rows, edges):
    rows = rows.copy()
    for u, v in edges:
        assert rows[u] & (1 << v)
        rows[u] ^= 1 << v
    return rows

T3, T4 = deletions(3), deletions(4)
arcs = [(u,v) for u,row in enumerate(D) for v in bits(row)]
rev = reverse(D)
assert all(strong(D, rev, T) for T in T4)
light = []
rem = []
for i,(u,v) in enumerate(arcs):
    if D[u].bit_count() == 4 or rev[v].bit_count() == 4:
        light.append(i)
    else:
        H = remove(D, [(u,v)])
        hr = reverse(H)
        if all(strong(H, hr, T) for T in T4):
            rem.append(i)
assert (len(light), len(rem)) == (56, 9)
print("seed deletion checks:", len(T4), "removable arcs:", [arcs[i] for i in rem])

# For every |T| <= 2 and nontrivial directed cut (L,R) of D-T,
# index its crossing arcs. More than five cannot drop to one after deleting F.
tail = [0] * n
head = [0] * n
for i,(u,v) in enumerate(arcs):
    tail[u] |= 1 << i
    head[v] |= 1 << i

def unions(single):
    table = [0] * (V+1)
    for m in range(1, V+1):
        b = m & -m
        table[m] = table[m ^ b] | single[b.bit_length()-1]
    return table

out, inc = unions(tail), unions(head)
cuts = set()
for T in T3:
    live = V ^ T
    L = (live-1) & live
    while L:
        C = out[L] & inc[live ^ L]
        if C.bit_count() <= 5:
            cuts.add(C)
        L = (L-1) & live
assert 0 not in cuts

# A cut contained in F destroys connectivity. A cut with C-F={e}
# makes e a strong bridge of B-T, provided B-T is strongly connected.
rem_mask = sum(1 << i for i in rem)
bridge = {}
for C in cuts:
    for i in bits(C & rem_mask):
        key = C ^ (1 << i)
        bridge[key] = bridge.get(key, 0) | (1 << i)

raw = legal = 0
hist = Counter()
best = -1
for p in combinations(rem, 2):
    for q in combinations(light, 2):
        raw += 1
        ids = p + q
        F = [arcs[i] for i in ids]
        if len({u for u,v in F}) != 4 or len({v for u,v in F}) != 4:
            continue
        legal += 1
        fm = sum(1 << i for i in ids)
        sub = fm
        hit = 0
        while sub not in cuts:
            hit |= bridge.get(sub, 0)
            if sub == 0:
                hit &= ~fm
                score = hit.bit_count()
                hist[score] += 1
                if score > best:
                    best, best_F, best_hit = score, F.copy(), hit
                break
            sub = (sub-1) & fm

print("raw:", raw, "distinct-tail/distinct-head:", legal,
      "strong B:", sum(hist.values()), "not strong 3:", legal-sum(hist.values()))
print("histogram (# simultaneously 3-critical : # strong B):", sorted(hist.items()))
print("maximum:", best, "/7; attaining F:", best_F)

# Independently verify the attainer by reachability on all deletion sets.
B = remove(D, best_F)
br = reverse(B)
assert all(strong(B, br, T) for T in T3)
cert = {}
for i in rem:
    u,v = arcs[i]
    if (u,v) in best_F:
        continue
    H = remove(B, [(u,v)])
    hr = reverse(H)
    failures = [T for T in T3 if not strong(H, hr, T)]
    assert bool(failures) == bool(best_hit & (1 << i))
    if failures:
        T = failures[0]
        L = reachable(H, u, V ^ T)
        assert not ((L | T) & (1 << v))
        cert[u,v] = {"T": list(bits(T)), "reachable_from_tail": list(bits(L))}
print("attainer B deletion checks passed:", len(T3), "criticality certificates:", cert)
```
