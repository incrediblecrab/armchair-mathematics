```python
from itertools import combinations, permutations
from collections import Counter
from functools import cache

P = (38, 37, 88, 112, 78, 89, 27)
H = [(7, 0)]
for i, j in ((0, 1), (1, 2), (2, 3), (4, 5), (5, 6)):
    H.extend(((7+i, j), (7+j, i)))
E = set(H) | {(i, 7+i) for i in range(4)}
for i, r in enumerate(P):
    for j in range(7):
        if r >> j & 1:
            E.update(((i, j), (7+j, 7+i)))

def rows(n, edges):
    a = [0]*n
    for u, v in edges:
        a[u] |= 1 << v
    return a

def port_index(ports):
    return {sum(ports[j] for j in range(4) if b >> j & 1): b for b in range(16)}

def cut_types(m):
    # For each possible L, enumerate cuts with zero crossings or a single
    # retained heavy crossing. Record only what the inter-copy wires can see.
    keep = [i for i in range(11) if i not in m]
    a = rows(14, E - {H[i] for i in m})
    tails = [1 << H[i][0] for i in m]
    heads = [1 << H[i][1] for i in m]
    tm, hm = sum(tails), sum(heads)
    ti, hi = port_index(tails), port_index(heads)
    heavy = [(i, 1 << H[i][0], 1 << H[i][1]) for i in keep]
    types = {i: {} for i in [-1] + keep}
    full = (1 << 14)-1
    union = [0]*(full+1)
    twice = [0]*(full+1)
    for L in range(full+1):
        if L:
            b = L & -L
            prev = L ^ b
            row = a[b.bit_length()-1]
            union[L] = union[prev] | row
            twice[L] = twice[prev] | (union[prev] & row)
        N = union[L] & ~L
        size = N.bit_count()
        if size > 4:
            continue
        single = N & ~twice[L]
        cases = [(-1, N, 0)] if size <= 3 else []
        cases.extend((i, N ^ v, v) for i, u, v in heavy if L & u and single & v)
        for i, required, protected in cases:
            R0 = full ^ (L | required)
            # Other deleted vertices outside L can be restored to R unless
            # they are incoming ports: no internal arc from L enters them.
            extra = R0 & hm & ~protected
            z = extra
            while True:
                cost = required.bit_count() + z.bit_count()
                if cost <= 3:
                    R = R0 ^ z
                    key = (ti[L & tm], hi[R & hm], bool(L), bool(R))
                    if cost < types[i].get(key, 4):
                        types[i][key] = cost
                if not z:
                    break
                z = (z-1) & extra
    return {i: tuple(sorted((c, *key) for key, c in d.items()))
            for i, d in types.items()}

data = {}
local_hist = Counter()
for m in combinations(range(11), 4):
    if len({H[i][0] for i in m}) != 4 or len({H[i][1] for i in m}) != 4:
        continue
    t = cut_types(m)
    missing = sum(not t[i] for i in t if i != -1)
    local_hist[missing] += 1
    if not missing:
        data[m] = t
assert local_hist == {0: 29, 1: 36, 2: 32, 3: 4}
print("local histogram independently reproduced:", sorted(local_hist.items()), flush=True)

perms = list(permutations(range(4)))
images = [[sum(1 << p[j] for j in range(4) if a >> j & 1) for p in perms]
          for a in range(16)]
ok = [[sum(1 << pi for pi, image in enumerate(images[a]) if not image & b)
       for b in range(16)] for a in range(16)]
ALL = (1 << 576)-1

@cache
def cart(x, y):
    return sum(y << (24*i) for i in range(24) if x >> i & 1)

@cache
def compatible_cuts(A, B, proper=False):
    # Bit 24*p+q denotes the independent A->B and B->A permutations.
    result = 0
    for ca, ta, ha, la, ra in A:
        for cb, tb, hb, lb, rb in B:
            if ca+cb > 3:
                break
            if proper and (not (la or lb) or not (ra or rb)):
                continue
            result |= cart(ok[ta][hb], ok[tb][ha])
            if result == ALL:
                return result
    return result

hist, strong_hist = Counter(), Counter()
best = None
for ma, A in data.items():
    for mb, B in data.items():
        strong = ALL ^ compatible_cuts(A[-1], B[-1], True)
        witnesses = ([compatible_cuts(A[i], B[-1]) for i in A if i != -1] +
                     [compatible_cuts(A[-1], B[i]) for i in B if i != -1])
        bins = [ALL]
        for w in witnesses:
            bins = [(x & w) | (y & (ALL ^ w))
                    for x, y in zip(bins+[0], [0]+bins)]
        assert sum(b.bit_count() for b in bins) == 576
        for d, b in enumerate(bins):
            hist[d] += b.bit_count()
            s = b & strong
            strong_hist[d] += s.bit_count()
            if s and (best is None or d < best[0]):
                idx = (s & -s).bit_length()-1
                best = (d, ma, mb, perms[idx//24], perms[idx%24],
                        tuple(bool(w >> idx & 1) for w in witnesses))

print("ordered survivor wirings:", sum(hist.values()))
print("without endpoint witness among 14 retained heavy arcs -> all wirings:",
      sorted((d,c) for d,c in hist.items() if c))
print("same histogram restricted to strongly 4-connected wirings:",
      sorted((d,c) for d,c in strong_hist.items() if c))
print("strong:", sum(strong_hist.values()), "minimal and strong:", strong_hist[0])

def reach(a, u, blocked):
    seen = todo = 1 << u
    while todo:
        b = todo & -todo
        new = a[b.bit_length()-1] & ~(seen | blocked)
        seen |= new
        todo = (todo ^ b) | new
    return seen

def bits(s):
    return sum(1 << i for i in s)

if best is not None:
    d, ma, mb, p, q, predicted = best
    print("best: missing, A matching, B matching, p, q:", d, ma, mb, p, q)
    D, retained, exits = set(), [], {}
    for off, m in ((0, ma), (14, mb)):
        D.update((off+u, off+v) for u,v in E - {H[i] for i in m})
        retained.extend((off+u, off+v) for i,(u,v) in enumerate(H) if i not in m)
    for off, m, other, perm in ((0, ma, mb, p), (14, mb, ma, q)):
        tails = {off+H[i][0] for i in m}
        for j, i in enumerate(m):
            arc = (off+H[i][0], 14-off+H[other[perm[j]]][1])
            exits[arc] = tails - {arc[0]}
            D.add(arc)
    V = range(28)
    a, r = rows(28, D), rows(28, ((v,u) for u,v in D))
    assert len(D) == 126 and not any(u == v for u,v in D)
    print("degree histogram (in,out):",
          dict(Counter((r[u].bit_count(), a[u].bit_count()) for u in V)))
    checks = 0
    for size in range(4):
        for S in combinations(V, size):
            b = bits(S)
            live = ((1 << 28)-1) ^ b
            root = (live & -live).bit_length()-1
            assert reach(a, root, b) == reach(r, root, b) == live
            checks += 1
    assert checks == 3683
    cert = {}
    for u,v in sorted(D):
        aa = a.copy()
        aa[u] ^= 1 << v
        if a[u].bit_count() == 4:
            S = tuple(w for w in V if aa[u] >> w & 1)
        elif r[v].bit_count() == 4:
            S = tuple(w for w in V if w != u and r[v] >> w & 1)
        elif (u,v) in exits:
            S = tuple(sorted(exits[u,v]))
        else:
            assert (u,v) in retained
            eligible = [w for w in V if w not in (u,v)]
            S = next((T for size in range(4) for T in combinations(eligible, size)
                      if not reach(aa, u, bits(T)) & (1 << v)), None)
        if S is not None:
            assert len(S) <= 3 and u not in S and v not in S
            assert not reach(aa, u, bits(S)) & (1 << v)
        cert[u,v] = S
    assert tuple(cert[e] is not None for e in retained) == predicted
    assert sum(S is None for S in cert.values()) == d
    print("direct replay: strength deletions passed:", checks,
          "critical arcs:", len(D)-d, "removable:", [e for e in cert if cert[e] is None])
    print("retained arc certificates (None = removable):", [(e, cert[e]) for e in retained])
    if not d:
        print("COUNTEREXAMPLE; vertices A:x0..x6,y0..y6 then B in same order")
        print("all (tail,head,S) certificates:", [(u,v,S) for (u,v),S in cert.items()])
```
