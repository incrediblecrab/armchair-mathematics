```python
from itertools import permutations, product
from collections import Counter
from functools import lru_cache

# Full base-4 encoding: coordinate i has place value 4**i.
P = (0, 1, 2, 4, 8, 3, 5, 9)
L = [sum(((v >> i) & 1) << (2*i) for i in range(5)) for v in range(32)]
def add(x, y):
    return x ^ y ^ (((x & y) & 341) << 1)
def neg(x):
    return x ^ ((x & 341) << 1)
choices = [[L[p] + 2*L[h] for h in range(32)] for p in P[5:]]
W = 1024
unit = (1 << W) - 1
rep = sum(1 << (j*W) for j in range(26))
rot = {}
for step in (1, 4, 16, 64, 256):
    for t in (1, 2, 3):
        m = sum(1 << i for i in range(W) if (i // step) % 4 < 4-t)
        rot[step, t] = (m*rep, (unit ^ m)*rep, step*t, step*(4-t))
ops = [[rot[s, x//s % 4] for s in (1,4,16,64,256) if x//s % 4]
       for x in range(W)]
def move(b, x):
    for lo, hi, l, r in ops[x]:
        b = ((b & lo) << l) | ((b & hi) >> r)
    return b
def packet(b, x):
    b |= move(b, x) << W
    return b | (move(b, add(x,x)) << (2*W))
def layer(b, j):
    return (b >> (W*j)) & unit

cm = {d: [sum(1 << x for x in range(W) if x//256 % d == a)
          for a in range(d)] for d in (2,4)}
def fullmask(b, d, n):
    ans = 0
    for j in range(1, n+1):
        row = layer(b, 20-j)
        for a in range(d):
            m = cm[d][-a % d]
            if row & m == m:
                ans |= 1 << (j*d+a)
    return ans
def hists(n, d):
    if d == 1:
        yield (n,)
    else:
        for i in range(n+1):
            for h in hists(n-i, d-1):
                yield (i,)+h
@lru_cache(None)
def possible(h):
    d = len(h)
    a = [1] + [0]*(d-1)
    for v, c in enumerate(h):
        for _ in range(c):
            a = [a[b] | (a[(b-v) % d] << 1) for b in range(d)]
    return sum(1 << (j*d+b) for j in range(sum(h)+1)
               for b in range(d) if a[b] >> j & 1)
@lru_cache(None)
def left(d, f):
    return tuple(h for h in hists(11,d) if not possible(h) & f)

B = 1
for p in P[:5]:
    B = packet(B, L[p])
residual = {}
for x in choices[0]:
    b1 = packet(B,x)
    for y in choices[1]:
        b2 = packet(b1,y)
        for z in choices[2]:
            b = packet(b2,z)
            if (b >> (20*W) | b >> (4*W)) & 1:
                continue
            d = 2 if (x|y|z) & 512 else 4
            hs = left(d, fullmask(b,d,11))
            if hs:
                residual[x,y,z] = (d,hs)
assert len(residual) == 113

# Enumerate affine relabelings of the parity set. Re-normalizing the first
# five lifted points, with all choices of transverse shear, gives lift orbits.
frames = []
for fr in permutations(range(8), 5):
    u = P[fr[0]]
    cols = [P[i]^u for i in fr[1:]]
    span = [0]
    for v in cols:
        span += [s^v for s in span]
    if len(set(span)) < 16 or any((u^span[p]) not in P for p in P[5:]):
        continue
    ids = tuple(P.index(u^span[p]) for p in P[5:])
    inv = [span.index(i) for i in range(16)]
    frames.append((fr,ids,inv))
even2mask = {2*L[h]:h for h in range(32)}
def orbit(key):
    points = tuple(L[p] for p in P[:5]) + key
    out = set()
    for fr,ids,inv in frames:
        a = points[fr[0]]
        v = [add(points[i],neg(a)) for i in fr[1:]]
        tail = []
        for p,idx in zip(P[5:],ids):
            t = a
            for i in range(4):
                if p >> i & 1:
                    t = add(t,v[i])
            h = even2mask[add(points[idx],neg(t))]
            tail.append(L[p] + 2*L[inv[h&15] | (h&16)])
        for s in L[:16]:
            out.add(tuple(x ^ (2*s if x&512 else 0) for x in tail))
    return out

todo = set(residual)
reps = []
while todo:
    key = min(todo)
    orb = orbit(key)
    assert key in orb and orb <= todo and all(residual[t] == residual[key] for t in orb)
    reps.append((key,len(orb)))
    todo -= orb
print("orbits (base-4 encoded tail, size):", reps, flush=True)

def sub(h, a):
    return tuple(c-(i == a) for i,c in enumerate(h))

total = Counter()
for key,mult in reps:
    b = B
    for x in key:
        b = packet(b,x)
    d, hs = residual[key]
    # An individual value is possible only if it cannot be closed using
    # already assigned positions and the remaining quotient histogram.
    f1 = {}
    for x in range(W):
        t = b | (move(b,x) << W)
        if not ((t >> (4*W) | t >> (20*W)) & 1):
            f1[x] = fullmask(t,d,10)
    r = layer(b,2) | layer(b,18)
    badsum = [bool(r >> neg(s) & 1) for s in range(W)]
    # Necessary pair compatibility, including equal pairs. Use capacities
    # 3 for a surviving loop, 1 otherwise. Histograms need enough capacity
    # in every residue separately, also after fixing any support vertex.
    adj = {}
    loops = 0
    for x in f1:
        adj[x] = sum(1 << y for y in f1 if y != x and not badsum[add(x,y)])
        if not badsum[add(x,x)]:
            loops |= 1 << x
    def cap(s):
        return s.bit_count() + 2*(s & loops).bit_count()
    counts = Counter()
    pending = []
    for h in hs:
        counts["root"] += 1
        dom = sum(1 << x for x,f in f1.items()
                  if h[a := x//256 % d] and not possible(sub(h,a)) & f)
        if any(cap(dom & cm[d][a]) < k for a,k in enumerate(h)):
            counts["single/loop capacity"] += 1
            continue
        while dom:
            kill = 0
            scan = dom
            while scan:
                bit = scan & -scan
                scan -= bit
                x = bit.bit_length()-1
                nb = (adj[x] | bit) & dom
                if any(cap(nb & cm[d][a]) < k for a,k in enumerate(h)):
                    kill |= bit
            if not kill:
                break
            dom ^= kill
        if not dom:
            counts["pair core"] += 1
        else:
            counts["open"] += 1
            pending.append((h, tuple((dom&m).bit_count() for m in cm[d])))
    for label,n in counts.items():
        total[label] += mult*n
    print(key, "multiplicity", mult, dict(counts), "open histogram/domain sizes", pending, flush=True)
print("lift-histogram counts:", dict(total))
```
