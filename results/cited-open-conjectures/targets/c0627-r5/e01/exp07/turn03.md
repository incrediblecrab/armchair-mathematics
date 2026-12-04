```python
from itertools import product
from functools import lru_cache
from time import monotonic

# A profile is a 4x4 array of length bitsets, packed into one integer.
# For each prefix cardinality, keep inclusion-minimal profiles. To bound
# runtime, we may replace profiles by their intersection: success remains
# a universal certificate, while failure of the compressed test is inconclusive.
W = 192
F = (1 << W)-1
ROW = (1 << (4*W))-1
PATS = (1, 3, 5, 7)
CAP = 48
start = monotonic()

def bitfields(indices):
    return sum(F << (i*W) for i in indices)

swaps = [(3*W, bitfields(i for i in range(16) if i & 1 and not i & 4)),
         (6*W, bitfields(i for i in range(16) if i & 2 and not i & 8))]

def transpose(x):
    for shift, mask in swaps:
        delta = (x ^ (x >> shift)) & mask
        x ^= delta | (delta << shift)
    return x

@lru_cache(None)
def moves(m):
    ps = [p for j,p in enumerate(PATS) if m >> j & 1]
    result = set()
    for xs in product(range(4), repeat=len(ps)):
        ell = sum(xs)
        h = sum(x for p,x in zip(ps,xs) if p & 2) % 4
        c = sum(x for p,x in zip(ps,xs) if p & 4) % 4
        result.add((4*((-ell)%4)+h, c, ell))
    return sorted(result)

def rotations(p):
    rows = [(p >> (4*a*W)) & ROW for a in range(4)]
    return [((s << (h*W)) & ROW) | (s >> ((4-h)*W))
            for s in rows for h in range(4)]

def step(rot, m):
    z = [0]*4
    for j,c,ell in moves(m):
        z[c] |= rot[j] << ell
    return transpose(sum(x << (4*c*W) for c,x in enumerate(z)))

def compress(raw):
    front = []
    for p in sorted(raw, key=lambda x:(x.bit_count(),x)):
        if any((p & q) == q for q in front):
            continue
        if len(front) < CAP:
            front.append(p)
        else:
            j = min(range(len(front)), key=lambda j:(front[j] & ~p).bit_count())
            front[j] &= p
    return front

def advance(D):
    out = [set() for _ in range(len(D)+4)]
    for k,layer in enumerate(D):
        for p in layer:
            rot = rotations(p)
            for m in range(16):
                out[k+m.bit_count()].add(step(rot,m))
    return [compress(s) for s in out]

def add_extra(D, a, b):
    out = [set() for _ in range(len(D)+1)]
    for k,layer in enumerate(D):
        out[k].update(layer)
        for p in layer:
            v = p
            for i,j in product(range(4),repeat=2):
                cell = (p >> ((4*i+j)*W)) & F
                for x in (1,2,3):
                    dst = 4*((i+x*a)%4) + (j+x*b)%4
                    v |= (cell << x) << (dst*W)
            out[k+1].add(v)
    return [compress(s) for s in out]

def check(D, r):
    # d = 2*h+2: reflect the right h buckets. Split the three types
    # supported entirely on the middle two coordinates as 1 on L, 2 on R.
    h, n, t = (r-3)//2, (7*r-5)//3, 4*r
    assert 3*(4*h+2)<W
    L = add_extra(D,1,0)
    R = add_extra(add_extra(D,1,0),1,1)
    def dual(p):
        z = 0
        for a,b in product(range(4),repeat=2):
            u = (p >> ((4*((-b)%4)+(-a)%4)*W)) & ((1 << (t+1))-1)
            u = int(format(u,'0%db'%(t+1))[::-1],2)
            z |= u << ((4*a+b)*W)
        return z
    bad, total = [], 0
    for k in range(len(L)):
        j = n-k
        if not 0<=j<len(R):
            continue
        rev = list(map(dual,R[j]))
        missing = sum(not (p & q) for p in L[k] for q in rev)
        total += len(L[k])*len(rev)
        if missing:
            bad.append((k,missing))
    print("r",r,"abstract profile pairs",total,
          "uncertified pairs by left cardinality",bad,flush=True)

D = [[1]]
for h in range(1,17):
    if monotonic()-start > 200:
        print("stopping before next layer",flush=True)
        break
    D = advance(D)
    print("buckets",h,"retained profiles",sum(map(len,D)),
          "seconds",round(monotonic()-start,1),flush=True)
    if h in (4,7,10,13):
        check(D, 2*h+3)
```
