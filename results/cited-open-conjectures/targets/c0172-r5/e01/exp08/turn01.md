```python
from collections import Counter, defaultdict, deque
from functools import lru_cache
from itertools import product, combinations
import numpy as np

def edge(u, v):
    return tuple(sorted((u, v)))

def incidences(faces):
    d = defaultdict(list)
    for f in faces:
        for u, v in combinations(f, 2):
            d[edge(u, v)].append(next(w for w in f if w not in (u, v)))
    return d

def cap(n, apex, fan=None):
    if fan is None:
        return [tuple(sorted((apex, i, (i+1) % n))) for i in range(n)]
    return [tuple(sorted((fan, (fan+i) % n, (fan+i+1) % n)))
            for i in range(1, n-1)]

def flips(faces):
    inc = incidences(faces)
    for (x, y), (a, b) in inc.items():
        if edge(a, b) not in inc:
            old = {tuple(sorted((x, y, z))) for z in (a, b)}
            new = {tuple(sorted((a, b, z))) for z in (x, y)}
            yield frozenset((faces-old) | new)

def rooted_disk(faces, h, l, r):
    # Number vertices by walking the triangular faces from the directed spoke h,l.
    inc = incidences(faces)
    num = {h: 0, l: 1, r: 2}
    q = deque([(h, l, None)])
    seen = set()
    while q:
        u, v, prev = q.popleft()
        for w in inc[edge(u, v)]:
            f = tuple(sorted((u, v, w)))
            if w == prev or f in seen:
                continue
            seen.add(f)
            if w not in num:
                num[w] = len(num)
            q.extend(((u, w, v), (w, v, u)))
    assert len(seen) == len(faces)
    return tuple(sorted(edge(num[u], num[v]) for u, v in inc))

def slits(sphere):
    # Delete one edge. The two incident faces become the quadrilateral outer face.
    for (x, y), (a, b) in incidences(sphere).items():
        disk = sphere - {tuple(sorted((x, y, z))) for z in (a, b)}
        outer = (x, a, y, b)
        for i, h in enumerate(outer):
            l, r = outer[i-1], outer[(i+1) % 4]
            yield rooted_disk(disk, h, l, r)
            yield rooted_disk(disk, h, r, l)

hexagon = frozenset(cap(6, 6) + cap(6, 7))
pentagons = set()
for p, q in product([None, *range(5)], repeat=2):
    a, b = cap(5, 5, p), cap(5, 6, q)
    rim = {edge(i, (i+1) % 5) for i in range(5)}
    if set(incidences(a)) & set(incidences(b)) == rim:
        pentagons.add(frozenset(a+b))
flipped = {g for f in pentagons for g in flips(f)}
tiles = {
    "slit_hexagonal_bipyramid": set(slits(hexagon)),
    "slit_flipped_double_pentagon": {t for g in flipped for t in slits(g)}
}
pop = np.array([i.bit_count() for i in range(16)], dtype=np.uint8)

@lru_cache(None)
def assignments(n):
    k = np.arange(4**(n-1), dtype=np.uint32)
    return [np.zeros(len(k), dtype=np.uint32)] + [(k >> (2*i)) & 3 for i in range(n-1)]

@lru_cache(None)
def records(E):
    n = 1 + max(max(e) for e in E)
    c = assignments(n)  # hub 0 has color 0; no properness condition
    bits = [1 << x for x in c]
    masks, ok = [], np.ones(len(c[0]), dtype=bool)
    for v in range(n):
        nbr = [b if a == v else a for a, b in E if v in (a, b)]
        m = np.bitwise_or.reduce([bits[w] for w in nbr])
        masks.append(m)
        if v >= 3:
            ok &= pop[m] >= min(3, len(nbr))
    code = (c[1]<<14) | (c[2]<<12) | (masks[1]<<8) | (masks[2]<<4) | masks[0]
    return frozenset((x>>14, (x>>12)&3, (x>>8)&15, (x>>4)&15, x&15)
                     for x in map(int, np.unique(code[ok])))

def fan_demands(k):
    # All records needed to replace a length-k interval of a bare wheel.
    # In a valid bare wheel every rim color differs from the hub color.
    d = set()
    for c in product((1, 2, 3), repeat=k+1):
        if any(c[i] == c[i+2] for i in range(k-1)):
            continue
        if c[0] != 1 or c[-1] == 3:  # representatives under colors fixing 0
            continue
        d.add((c[0], c[-1], 1 | (1<<c[1]), 1 | (1<<c[-2]),
               sum(1<<j for j in set(c))))
    return d

demands = [fan_demands(k) for k in range(1, 9)]

def emulates(R):
    by = defaultdict(list)
    for l, r, a, b, h in R:
        by[l,r].append((a,b,h))
    @lru_cache(None)
    def covers(l,r,a,b,h):
        return any(A&a == a and B&b == b and H&h == h for A,B,H in by[l,r])
    return tuple(k for k, d in enumerate(demands, 1)
                 if all(covers(*rec) for rec in d))

wheel5 = sum(len(set(c[1:])) >= 3 and
             all(len({c[0], c[1+(i-1)%5], c[1+(i+1)%5]}) == 3 for i in range(5))
             for c in product(range(4), repeat=6))
print("bare W5, unrestricted labeled maps:", wheel5)
assert wheel5 == 120
for name, alphabet in tiles.items():
    hist, sizes, misses = Counter(), [], []
    for E in sorted(alphabet):
        R = records(E)
        ks = emulates(R)
        hist[ks[0] if ks else 0] += 1
        sizes.append(len(R))
        if not ks:
            misses.append(E)
    print(name, "rooted tiles:", len(alphabet), "distinct record sets:",
          len({records(E) for E in alphabet}), "record count range:", (min(sizes),max(sizes)),
          "least emulated wheel interval (0=none):", sorted(hist.items()))
    if misses:
        print("first non-emulator (H,L,R=0,1,2):", misses[0])
```
