```python
import itertools, functools, random, time
from collections import Counter
import numpy as np

# Certify entire families: F consists of n terms on a single affine
# graph, sheared to label zero. R is the remaining part of the doubled
# cube. Its vertical labels in C4^2 are arbitrary subject to total zero.
start = time.monotonic()
def add(a,b):
    return a ^ b ^ (((a & b) & 85) << 1)
def neg(a):
    return a ^ ((a & 85) << 1)
def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

X = [sum(((x>>i)&1)<<(2*i) for i in range(4)) for x in range(16)]
P = [3**i for i in range(16)]
prof = [tuple(i//p%3 for p in P[:8]) for i in range(6561)]
pa, pb = [], []
for pi in itertools.permutations(range(4)):
    for t in range(16):
        w = [P[t ^ sum(((x>>i)&1)<<pi[i] for i in range(4))] for x in range(16)]
        pa.append(w[:8])
        pb.append(w[8:])
pp = np.array(prof, dtype=np.int32)
oa = (pp @ np.array(pa, dtype=np.int32).T).copy(order="C")
ob = (pp @ np.array(pb, dtype=np.int32).T).copy(order="C")
def orbit(a):
    hi,lo = divmod(a,6561)
    return oa[lo]+ob[hi]

full = (1<<256)-1
full3 = (1<<64)-1
mask = [[sum(1<<v for v in range(256) if ((v>>(2*i))&3) < 4-u)
         for u in range(4)] for i in range(4)]
def shift(s,a):
    if s in (0,full) or not a: return s
    for i in range(4):
        u = (a>>(2*i)) & 3
        if u:
            m = mask[i][u]
            s = ((s&m)<<(u<<(2*i))) | ((s&(full^m))>>((4-u)<<(2*i)))
    return s
revtab = [[sum(1<<neg(i*8+j) for j in range(8) if b>>j&1) for b in range(256)]
          for i in range(32)]
@functools.lru_cache(120000)
def rev(s):
    if s in (0,full): return s
    r = 0
    for t in revtab:
        r |= t[s&255]
        s >>= 8
        if not s: break
    return r
@functools.lru_cache(150000)
def mink(s,t):
    if not s or not t: return 0
    if s.bit_count()+t.bit_count()>64: return full3
    if s.bit_count()>t.bit_count(): s,t=t,s
    r = 0
    for a in bits(s):
        r |= shift(t,a)
        if r==full3: break
    return r
half = []
for pr in prof:
    D = [1]
    for x,c in zip(X,pr):
        for _ in range(c):
            D.append(0)
            for k in range(len(D)-1,0,-1):
                D[k] |= shift(D[k-1],x)
    half.append(D)
kernels = set()
for a in range(256):
    if not a&85: continue
    for b in range(a+1,256):
        if not b&85 or (a&85)==(b&85): continue
        kernels.add(sum(1<<add(u,v) for u in (0,a,add(a,a),neg(a))
                        for v in (0,b,add(b,b),neg(b))))
kernels = sorted(kernels)
assert len(kernels)==560
def hasK(c):
    return bool(c&1) and any(c&g==g for g in kernels)

def test(code,n):
    b,a = divmod(code,6561)
    F,G = half[a],half[b]
    @functools.lru_cache(None)
    def layer(k):
        if not 0<=k<=n: return 0
        out = 0
        for r in range(4):
            s = 0
            for j in range(r,min(k,len(G)-1)+1,4):
                if k-j < len(F):
                    s |= mink(F[k-j],G[j])
                    if s==full3: break
            out |= s<<(64*r)
        return out
    ks = (8,12,16)
    cover = [layer(k) for k in ks]
    if hasK(cover[0]&cover[1]&cover[2]): return "flat"
    for i,k in enumerate(ks):
        cover[i] |= rev(layer(32-k))
    if hasK(cover[0]&cover[1]&cover[2]): return "complement"
    # Any seven chosen residual positions contain a nonempty vertically
    # zero subset U, by D(C4^2)=7. Both U and R\U are then usable.
    # Intersect guarantees over every possible U, separately for each
    # target. Different seven-sets may certify different targets.
    R = [x for x,c in zip(X,prof[a]+prof[b]) for _ in range(2-c)]
    if len(R)<7: return "open"
    rng = random.Random(code)
    @functools.lru_cache(None)
    def extra(d,h):
        return tuple(shift(layer(k-d),h) | shift(rev(layer(32-k-d)),neg(h))
                     for k in ks)
    seen = set()
    for trial in range(32):
        seven = tuple(sorted(R[:7] if not trial else rng.sample(R,7)))
        if seven in seen: continue
        seen.add(seven)
        states = {(0,0)}
        for x in seven:
            states |= {(d+1,add(h,x)) for d,h in states}
        sure = [full^c for c in cover]
        for d,h in sorted(states,reverse=True):
            if not d: continue
            z = extra(d,h)
            for i in range(3): sure[i] &= z[i]
            if not any(sure): break
        for i in range(3): cover[i] |= sure[i]
        if hasK(cover[0]&cover[1]&cover[2]): return "seven"
    return "open"

# Generate full cube-orbit representatives by single deletions, with
# labelled weights as an independent check on the coverage.
reps = {3**16-1}
counts = [1]
for _ in range(16):
    counts = [sum(counts[max(0,k-2):k+1]) for k in range(len(counts)+2)]
for n in range(32,15,-1):
    stats = Counter()
    shapes = Counter()
    first = None
    children = set()
    for c in sorted(reps):
        b,a = divmod(c,6561)
        p = prof[a]+prof[b]
        kind = test(c,n)
        stats[kind] += len(np.unique(orbit(c)))
        shapes[kind] += 1
        if kind=="open" and first is None: first=p
        if n>16:
            for j,m in enumerate(p):
                if m: children.add(int(orbit(c-P[j]).min()))
    assert sum(stats.values())==counts[n]
    print(n, "labelled", dict(stats), "orbits", dict(shapes),
          "first open", first, "sec", round(time.monotonic()-start,1), flush=True)
    if stats["open"] or time.monotonic()-start>175: break
    reps=children
```
