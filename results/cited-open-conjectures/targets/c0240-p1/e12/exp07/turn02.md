```python
from itertools import combinations, product
from collections import Counter
from math import gcd

def maximal(ms):
    ans = []
    for m in sorted(set(ms), key=int.bit_count, reverse=True):
        if not any(m & ~b == 0 for b in ans):
            ans.append(m)
    return ans

def submasks(b):
    x = b
    while True:
        yield x
        if not x:
            break
        x = (x-1) & b

def reps(q):
    n = 3*q
    units = [u for u in range(n) if gcd(u,n) == 1]
    seen = set()
    for f,g in combinations(range(1,q),2):
        for a,b in combinations(sorted(set(range(1,q))-{f,g}),2):
            for i,j in product(range(3),repeat=2):
                pts = (0,f,f+q,f+2*q,g,g+q,g+2*q,
                       a+(i+1)%3*q,a+(i+2)%3*q,b+(j+1)%3*q,b+(j+2)%3*q)
                d = sum(1<<p for p in pts)
                if d in seen:
                    continue
                orbit = {sum(1<<((u*p)%n) for p in pts) for u in units}
                seen.update(orbit)
                yield f,g,d,len(orbit)

def even_even_maxima(q,f,g,d):
    n = 3*q
    allbits = (1<<n)-1
    F,G = [sum(1<<(x+i*q) for i in range(3)) for x in (f,g)]
    ext = allbits ^ (F|G)
    ts = [((d<<t)|(d>>(n-t))) & allbits for t in range(n)]
    # For even parity on both fibers, the nine pairs of maximal
    # pair supports must EACH be coverable with the same exterior y.
    req = [(F ^ (1<<(f+i*q))) | (G ^ (1<<(g+j*q)))
           for i,j in product(range(3),repeat=2)]
    covers = [maximal(t & ext for t in ts if not r & ~t) for r in req]
    cur = [ext]
    for cover in sorted(covers,key=len):
        cur = maximal(x & y for x in cur for y in cover)
    return cur

def test_outside(mx):
    # Within one parity class, project away the two full fibers.
    # XORs must belong to down(mx). Compress exterior coordinates
    # downwards: XOR compatibility is preserved, and now the union of
    # x,y is the XOR of x and y\x, both in the compressed family.
    if max(x.bit_count() for x in mx) > 5:
        return "large-cube"
    place = {}
    for i,b in enumerate(mx):
        for x in submasks(b):
            place[x] = place.get(x,0) | (1<<i)
    w = Counter(place.values())
    # A singleton placement confines every member to one <=32-word cube.
    pool = [m for m in w if m.bit_count() >= 2]
    if sum(w[m] for m in pool) <= 32:
        return "weight"
    def seek(pool,need):
        if need <= 0:
            return True
        total = sum(w[m] for m in pool)
        while pool and total >= need:
            a = pool.pop()
            if seek([b for b in pool if a & b],need-w[a]):
                return True
            total -= w[a]
        return False
    for a in pool:
        # Designate one minimum-cardinality placement as anchor.
        ps = [b for b in pool if b!=a and a&b and b.bit_count()>=a.bit_count()]
        if seek(sorted(ps,key=w.get),33-w[a]):
            return "projection-survivor"
    return "clique"

for q in (9,15):
    statuses, weighted, shapes = Counter(), Counter(), Counter()
    unresolved = []
    for f,g,d,mult in reps(q):
        mx = even_even_maxima(q,f,g,d)
        status = test_outside(mx)
        statuses[status] += 1
        weighted[status] += mult
        shapes[(max(x.bit_count() for x in mx),len(mx))] += 1
        if status in ("large-cube","projection-survivor"):
            unresolved.append((f,g,d,status))
    assert sum(weighted.values()) == 9 * ((q-1)*(q-2)//2) * ((q-3)*(q-4)//2)
    print("q",q,"orbit counts",dict(statuses),"singleton-normalized counts",dict(weighted),
          "maximal exterior cube (dimension,number) histogram",sorted(shapes.items()),
          "first unresolved",unresolved[:12],flush=True)
```
