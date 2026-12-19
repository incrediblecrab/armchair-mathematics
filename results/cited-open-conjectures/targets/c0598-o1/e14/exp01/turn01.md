```python
from itertools import combinations, product
from collections import Counter

# Marks 0,1 are parked; 4,5 see only 2; 6,7 see only 3; 8 sees 2,3.
pairs = list(combinations(range(4, 9), 2))
idx = {p: i for i, p in enumerate(pairs)}

def vertices(mask):
    while mask:
        b = mask & -mask
        yield b.bit_length() - 1
        mask ^= b

def seed(code):
    A = [0] * 9
    for u, v in (list(combinations(range(4), 2)) +
                 [(2,4), (2,5), (3,6), (3,7), (2,8), (3,8)] +
                 [p for i, p in enumerate(pairs) if code >> i & 1]):
        A[u] |= 1 << v
        A[v] |= 1 << u
    return tuple(A)

def has_p6(A):
    full = (1 << len(A)) - 1
    def dfs(v, available, length):
        nxt = available & A[v]
        if length == 5:
            return bool(nxt)
        remaining = available & ~A[v]
        return any(dfs(w, remaining, length + 1) for w in vertices(nxt))
    return any(dfs(v, full ^ (1 << v), 1) for v in range(len(A)))

def parked(A):
    R = sum(1 << r for r in range(4, 9))
    N = [a | (1 << x) for x, a in enumerate(A)]
    assert ((1 << len(A)) - 1) & ~(N[0] | N[1]) == R
    W = [R & ~n for n in N]
    while True:
        spread = []
        for mask in W:
            s = 0
            for r in vertices(mask):
                s |= N[r] & R
            spread.append(s)
        new = W.copy()
        for x in range(len(A)):
            for y in vertices(N[x]):
                new[x] &= spread[y]
        if new == W:
            return W
        W = new

perms = []
for a, b, flip in product(range(2), repeat=3):
    p = {4:4+a, 5:5-a, 6:6+b, 7:7-b, 8:8}
    if flip:
        p = {k: ({4:6, 5:7, 6:4, 7:5, 8:8}[v]) for k,v in p.items()}
    perms.append(p)

def canonical(code, winners):
    images = []
    for p in perms:
        c = sum(1 << idx[tuple(sorted((p[u], p[v])))]
                for i,(u,v) in enumerate(pairs) if code >> i & 1)
        w = sum(1 << p[v] for v in vertices(winners))
        images.append((c,w))
    return min(images)

L, H = (1<<4)|(1<<5), (1<<6)|(1<<7)
stages = Counter()
base = set()
annotated = set()
first = Counter()
extensions = Counter()
for code in range(1 << len(pairs)):
    A = seed(code)
    if any((A[r] & H) == H for r in (4,5,8)):
        continue
    if any((A[r] & L) == L for r in (6,7,8)):
        continue
    stages["matching and doubleton misses"] += 1
    if has_p6(A):
        continue
    stages["also P6-free"] += 1
    W = parked(A)
    for u, v in product((16,32,48), (64,128,192)):
        if u & ~W[3] or v & ~W[2]:
            continue
        if any(not (A[r] & v) for r in vertices(u)):
            continue
        if any(not (A[r] & u) for r in vertices(v)):
            continue
        base.add(canonical(code, 0)[0])
        annotated.add(canonical(code, u | v))

# Require a winning 0-private reply to the least winning 2-private start.
# A winning reply must itself be able to switch back to BOTH residual colors.
for c, w in sorted(annotated):
    A = seed(c)
    r = next(vertices(w & L))
    for bits in range(32):
        m = 1 | (bits << 4)
        if not (m & (1 << r)) or not (m & w & H):
            continue
        if (m & L) == L or (m & H) == H:
            continue
        B = tuple(a | (((m >> i) & 1) << 9) for i,a in enumerate(A)) + (m,)
        if has_p6(B):
            continue
        first[(c,w)] += 1
        W = parked(B)
        if not ((w & L & ~W[3]) | (w & H & ~W[2])):
            extensions[(c,w)] += 1

print("Residual edge bits, least significant first:", pairs)
print("Labeled structural counts:", dict(stages))
print("Unannotated seed orbits after required switches and parked game:", sorted(base))
print("Annotated seed orbits:", len(annotated))
print("(edge code, winning vertex bitmask, P6-free first replies, replies retaining all required starts)")
for c,w in sorted(annotated):
    print(c,w,first[c,w],extensions[c,w])
```
