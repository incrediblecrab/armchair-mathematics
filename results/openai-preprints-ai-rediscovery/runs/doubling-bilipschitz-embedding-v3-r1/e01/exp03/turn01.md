```python
from collections import Counter
from functools import lru_cache

# Integer coordinates in units of 1/16; index 0 is the horizontal coordinate.
V = [(0,)*8, (16,)+(0,)*7]
E = [(0,1)]
axis = 0

def refine(V, E, axis, h):
    V = V.copy()
    newE = []
    for i, j in E:
        axis += 1
        a, b = V[i], V[j]
        def interp(t):
            nums = [(4-t)*s+t*u for s,u in zip(a,b)]
            assert all(n % 4 == 0 for n in nums)
            return tuple(n//4 for n in nums)
        q, m, p = (interp(t) for t in (1,2,3))
        plus = list(m); plus[axis] += h
        minus = list(m); minus[axis] -= h
        u = len(V)
        V.extend([q,tuple(plus),tuple(minus),p])
        newE.extend([(i,u),(u,u+1),(u,u+2),(u+1,u+3),(u+2,u+3),(u+3,j)])
    assert len(set(V)) == len(V)
    return V, newE, axis

def analyze(V):
    n = len(V)
    ds = [[sum((s-u)**2 for s,u in zip(a,b)) for b in V] for a in V]
    def mask(it):
        return sum(1 << i for i in it)
    def bits(m):
        while m:
            b = m & -m
            yield b.bit_length()-1
            m ^= b
    @lru_cache(None)
    def halves(t):
        return tuple(mask(i for i in range(n) if 4*row[i] <= t) for row in ds)
    @lru_cache(None)
    def cover(B,t):
        if not B: return ()
        H = halves(t)
        pivot = min(bits(B), key=lambda i: sum(bool(s & (1<<i)) for s in H))
        options = sorted((j for j in range(n) if H[j] & (1<<pivot)),
                         key=lambda j: -(B & H[j]).bit_count())
        maximal = []
        best = None
        for j in options:
            hit = B & H[j]
            if any(hit & s == hit for s in maximal): continue
            maximal.append(hit)
            c = (j,) + cover(B & ~hit,t)
            if best is None or len(c) < len(best): best = c
        return best
    records = []
    per_center = []
    for x,row in enumerate(ds):
        vals = []
        # Immediately above each squared-distance threshold gives the hardest
        # half-ball cover for this outer ball. Equality in both masks is intended.
        for t in sorted(set(row)):
            B = mask(i for i in range(n) if row[i] <= t)
            C = cover(B,t)
            assert all(any(4*ds[c][i] <= t for c in C) for i in bits(B))
            vals.append(len(C))
            records.append((len(C),x,t,tuple(bits(B)),C))
        per_center.append(max(vals))
    opt = max(per_center)
    print("vertices",n,"doubling constant",opt,"local maxima",dict(Counter(per_center)))
    print("first worst (size,x,t,B,C)",next(r for r in records if r[0]==opt))
    return ds

for level,h in [(1,4),(2,1)]:
    V,E,axis = refine(V,E,axis,h)
    ds = analyze(V)
    if level == 2:
        ids = [2,3,4,11]  # 2 is the first quarter point; find child apex explicitly below.
        origin = V[2]
        ids[-1] = next(i for i,p in enumerate(V) if p[0]==6 and p[1]==2 and sum(z*z for z in p[2:])==1)
        print("Gram-test indices",ids,"squared distances (units 1/256)",
              [[ds[i][j] for j in ids] for i in ids])
```
