```python
from itertools import product, combinations, combinations_with_replacement
from collections import Counter, defaultdict
from functools import lru_cache

omega = sorted((a for a in product(range(5), repeat=5)
                if sum(a) == 4 and 4 not in a[1:4]), reverse=True)
alpha = omega[16]
target = sum(alpha[i] * 4**(3-i) for i in range(4))
print("Omega' size, 17th tuple, target:", len(omega), alpha, target)

def cross(o, a, b):
    return (a[0]-o[0])*(b[1]-o[1]) - (a[1]-o[1])*(b[0]-o[0])

def twice_area(points):
    pts = sorted(set(points))
    def half(seq):
        out = []
        for p in seq:
            while len(out) >= 2 and cross(out[-2], out[-1], p) <= 0:
                out.pop()
            out.append(p)
        return out
    hull = half(pts)[:-1] + half(reversed(pts))[:-1]
    return sum(x*y1-y*x1 for (x,y),(x1,y1) in zip(hull, hull[1:]+hull[:1]))

@lru_cache(None)
def mixed(P, Q):
    twice = twice_area([(x+u,y+v) for x,y in P for u,v in Q]) - abs(cross(*P)) - abs(cross(*Q))
    assert twice >= 0 and twice % 2 == 0
    return twice // 2

def rank101(rows):
    pivots = {}
    for cols, coeff in rows:
        v = dict(zip(cols, coeff))
        while v:
            j = min(v)
            if j not in pivots:
                inv = pow(v[j], -1, 101)
                pivots[j] = {k:a*inv % 101 for k,a in v.items()}
                break
            c = v[j]
            for k,a in pivots[j].items():
                b = (v.get(k,0) - c*a) % 101
                if b:
                    v[k] = b
                else:
                    v.pop(k, None)
    return len(pivots)

base = ((0,0),(1,0),(0,1))
extra = sorted(set(product(range(4), repeat=2)) - set(base))
counts, areas, upperdims, dims = Counter(), Counter(), Counter(), Counter()
examples = {}
def record(key, value, witness):
    if key not in examples or value > examples[key][0]:
        examples[key] = (value, witness)

for B in combinations(extra, 2):
    A = base + B
    D = sorted({(sum(p[0] for p in four),sum(p[1] for p in four))
                for four in combinations_with_replacement(A,4)})
    idx = {p:i for i,p in enumerate(D)}
    placements = defaultdict(list)
    for x,y in D:
        for xx,yy in D:
            if yy != y or xx == x:
                continue
            for xxx,yyy in D:
                if xxx != x or yyy == y:
                    continue
                vertices = sorted(((x,y),(xx,y),(x,yyy)))
                i, j = min(x,xx), min(y,yyy)
                shape = tuple((u-i,v-j) for u,v in vertices)
                placements[shape].append(tuple(idx[p] for p in vertices))
    counts["surfaces"] += 1
    counts["surface-shapes"] += len(placements)
    for P,Q in combinations_with_replacement(sorted(placements), 2):
        counts["surface-pairs"] += 1
        M = mixed(P,Q)
        rp, rq = placements[P], placements[Q]
        ub = 70 - len(D) + len(rp) + len(rq)
        w = (B,P,Q,len(D),len(rp),len(rq),M,ub)
        record("largest mixed area", M, w)
        if ub >= 20:
            record("largest mixed area with row-count bound >=20", M, w)
        if M <= target:
            continue
        counts["area-qualified"] += 1
        areas[M] += 1
        upperdims[ub] += 1
        rank = rank101([(r,(1,1,1)) for r in rp] + [(r,(1,2,3)) for r in rq])
        dim = 70 - len(D) + rank
        dims[dim] += 1
        record("largest dimension above target", dim, w+(rank,))
        if ub >= 20:
            counts["area and row-count qualified"] += 1
        if dim >= 20:
            counts["area and rank qualified"] += 1
            if counts["area and rank qualified"] <= 8:
                print("survivor (extra exponents, P,Q, |D|, #P,#Q, mixed, upper, rank):", w+(rank,))

print("counts:", dict(counts))
print("mixed areas > target:", sorted(areas.items()))
print("dimension upper bounds above area target:", sorted(upperdims.items()))
print("actual dimensions above area target:", sorted(dims.items()))
for k,v in examples.items():
    print(k, v)
```
