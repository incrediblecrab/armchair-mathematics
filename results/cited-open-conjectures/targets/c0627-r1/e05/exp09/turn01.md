```python
from itertools import combinations
from functools import lru_cache
from math import comb, prod

q = 25
U = ((0,0,0), (1,0,0), (0,1,0), (0,0,1), (1,1,1))
A = (22,22,22,22,22)
C = (22,22,22,23,23)
P = list(combinations(range(q), 2))
D = [[{(x*a + (m-x)*b) % q: (x,m-x)
       for x in range(max(0,m-4), min(4,m)+1)} for a,b in P]
     for m in range(9)]

@lru_cache(None)
def heavy(u, m, s, h):
    t = (-h) % q
    v = [(-m*bit-t) % q for bit in u]
    r = [(150-m-t-sum(v)) % q, *v, t]
    d, rem = divmod(150-m-sum(r), q)
    eligible = [i for i in range(5) if r[i]+q <= A[i]+C[i]]
    if rem or not 0 <= d <= len(eligible):
        return None
    for J in combinations(eligible, d):
        n = [x+q*(i in J) for i,x in enumerate(r)]
        lo = [max(0,x-a) for x,a in zip(n,A)]
        hi = [min(x,c) for x,c in zip(n,C)]
        extra = (-s-sum(lo)) % q
        if extra > sum(hi)-sum(lo):
            continue
        b = lo[:]
        for i in range(5):
            take = min(extra, hi[i]-b[i])
            b[i] += take
            extra -= take
        assert extra == 0
        return tuple((x-y,y) for x,y in zip(n,b))
    return None

def certificate(u, i, j, m, s):
    for v,xy in D[m-s][i].items():
        for w,zt in D[s][j].items():
            hp = heavy(u,m,s,(v+w)%q)
            if hp is None:
                continue
            n = [a+b for a,b in hp]
            coords = [m*u[k]+sum(x*g[k] for x,g in zip(n,U)) for k in range(3)]
            coords += [s+sum(b for a,b in hp),
                       n[-1]+sum(x*y for x,y in zip(xy+zt,P[i]+P[j]))]
            assert sum(n)+sum(xy+zt) == 150 and all(x%q == 0 for x in coords)
            assert all(0 <= a <= cap and 0 <= b <= c
                       for (a,b),cap,c in zip(hp,A,C))
            ways = prod(comb(a,x)*comb(c,y) for a,c,(x,y) in zip(A,C,hp))
            ways *= prod(comb(4,x) for x in xy+zt)
            return dict(heights=(P[i],P[j]), light=(xy,zt), heavy=hp,
                        ordinary_sum=coords, indexed_contribution=ways)
    raise AssertionError("coverage without witness")

def scan(u):
    # Rows and columns index the height pairs at (u,0) and (u,1).
    full = (1 << len(P))-1
    unseen = [full]*len(P)
    hist = {}
    last = None
    print("u", u, "heavy_only", heavy(u,0,0,0))
    for bit in (0,1):
        dead = [P[i] for i in range(len(P))
                if not any(heavy(u,m,bit*m,h) is not None
                           for m in range(1,9) for h in D[m][i])]
        print("single cell", bit, "unresolved", len(dead), "examples", dead[:8])
    for m in range(17):
        hits = 0
        for s in range(max(0,m-8), min(8,m)+1):
            good = {h for h in range(q) if heavy(u,m,s,h) is not None}
            if not good:
                continue
            cols = [sum(1 << j for j,W in enumerate(D[s])
                        if any((v+w)%q in good for w in W))
                    for v in range(q)]
            for i,V in enumerate(D[m-s]):
                if not unseen[i]:
                    continue
                mask = 0
                for v in V:
                    mask |= cols[v]
                new = mask & unseen[i]
                if new:
                    hits += new.bit_count()
                    unseen[i] ^= new
                    last = (i,(new & -new).bit_length()-1,m,s)
        if hits:
            hist[m] = hits
        if not any(unseen):
            break
    holes = sum(x.bit_count() for x in unseen)
    assert sum(hist.values()) + holes == len(P)**2
    print("minimum light count histogram",hist,"unresolved",holes)
    if last:
        print("last-layer certificate",certificate(u,*last))
    if holes:
        print("first unresolved",next((P[i],P[(mask & -mask).bit_length()-1])
                                      for i,mask in enumerate(unseen) if mask))
    return holes

for u in ((1,1,0),(1,0,1),(0,1,1)):
    if scan(u) == 0:
        break
```
