```python
from functools import lru_cache
from math import comb

# Resolve the eight outstanding q=9 cases using two ordinary sites at cut 0.
q = 9
exceptions = [
    (caps,t) for caps in [(0,1,8,8),(1,0,8,8)] for t in (0,3,6)
] + [((1,1,7,8),0), ((1,1,8,7),0)]
width = 9*17 + 1
digit = (1 << width) - 1

@lru_cache(None)
def H(a,b):
    h = [0]*q
    for x in range(a+1):
        for y in range(b+1):
            h[(x-y)%q] += (comb(a,x)*comb(b,y)) << (width*(x+y))
    return h

def entry(h,j,g,u,v):
    return h[(-v-g*u)%q]*j[v]

for (a,b,c,d),t in exceptions:
    h,j = H(a,b),H(c,d)
    ordinary = [[entry(h,j,1,u,v) for v in range(q)] for u in range(q)]
    twist = [[entry(h,j,t,u,v) for v in range(q)] for u in range(q)]
    local = ordinary[0][0]
    pump_counts = tuple((local >> (width*n)) & digit for n in (8,10))
    assert all(pump_counts)
    P = [[int(u == v) for v in range(q)] for u in range(q)]
    seeds, totals = {}, []
    for r in range(1,10):
        closed = [sum(P[u][v]*twist[v][u] for v in range(q)) for u in range(q)]
        fixed = (closed[0] >> (width*r*q)) & digit
        total = (sum(closed) >> (width*r*q)) & digit
        totals.append(total)
        if fixed and r%2 not in seeds:
            seeds[r%2] = (r,fixed)
        if len(seeds) == 2:
            break
        P = [[sum(x*y for x,y in zip(row,col)) for col in zip(*ordinary)]
             for row in P]
    print("q9 exception caps,twist", (a,b,c,d), t, "8,10 loop counts", pump_counts,
          "parity seeds (rank,cut-0 count)", seeds, "initial full counts", totals)
    assert len(seeds) == 2 and all(totals)

# Stronger positive certificate: require exactly q selected indices at EACH
# site. Boolean powers then decide every rank by exact eventual repetition.
# Failure here is not failure of the unrestricted transfer.
def scan(q):
    site = 2*q-1
    I = tuple(1 << u for u in range(q))
    families = [(1,t) for t in range(q)] + [(-2,2)]
    bad = {f:0 for f in families}
    bad5 = {f:0 for f in families}
    example = {}
    max_steps = 0

    @lru_cache(None)
    def split(a,b):
        return [set((2*x-n)%q for x in range(max(0,n-b),min(a,n)+1))
                for n in range(q+1)]

    for a in range(site+1):
        for b in range(site-a+1):
            for c in range(site-a-b+1):
                d = site-a-b-c
                if max(a,b,c,d) >= q:
                    continue  # q identical copies give a cut-0 ordinary and twisted loop
                h,j = split(a,b),split(c,d)
                ok = [set() for _ in range(q)]
                for n in range(q+1):
                    for v in j[q-n]:
                        ok[v].update(h[n])
                def valid(g,u,v):
                    return (-v-g*u)%q in ok[v]
                for g,twists in [(1,range(q)),(-2,[2])]:
                    active = [t for t in twists if not any(
                        valid(g,u,u) and valid(t,u,u) for u in range(q))]
                    if not active:
                        continue
                    M = [sum(1 << v for v in range(q) if valid(g,u,v))
                         for u in range(q)]
                    close = {t:[sum(1 << v for v in range(q) if valid(t,v,u))
                                for u in range(q)] for t in active}
                    cache = {0:0}
                    def advance(bits):
                        if bits not in cache:
                            bit = bits & -bits
                            cache[bits] = M[bit.bit_length()-1] | advance(bits-bit)
                        return cache[bits]
                    seen, failed, P, r = {}, {t:[] for t in active}, I, 1
                    while P not in seen:
                        seen[P] = r
                        for t in active:
                            if not any(x & y for x,y in zip(P,close[t])):
                                failed[t].append(r)
                        P = tuple(advance(x) for x in P)
                        r += 1
                    start, period = seen[P], r-seen[P]
                    max_steps = max(max_steps,r-1)
                    rank5 = 5 if 5 < start else start + (5-start)%period
                    for t,holes in failed.items():
                        if holes:
                            f = (g,t)
                            bad[f] += 1
                            bad5[f] += int(rank5 in holes)
                            example.setdefault(f,((a,b,c,d),start,period,holes))
    print("q",q,"total cap/twist choices",comb(site+3,3)*len(families),
          "max distinct powers examined",max_steps,
          "choices missing some rank with exactly q/site",sum(bad.values()),
          "choices missing rank 5 with exactly q/site",sum(bad5.values()),
          "first restricted failure",next(iter(example.items()),None))

for exponent in (3,5,7,9,11,13):
    scan(exponent)
```
