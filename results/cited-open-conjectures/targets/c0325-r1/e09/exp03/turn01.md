```python
from itertools import combinations, product
from math import gcd
from collections import Counter

# Localize first to supports in {1,...,6}. Any nice extension must
# already satisfy both defining conditions on this rank-four flat.
T = list(combinations(range(1, 7), 3))
n = len(T)
ix = {a: i for i, a in enumerate(T)}
def bit(a):
    return 1 << ix[tuple(sorted(a))]
def mask(ts):
    return sum(bit(a) for a in ts)
def indices(m):
    while m:
        u = m & -m
        yield u.bit_length()-1
        m ^= u
def primitive(v):
    g = gcd(*v)
    if not g:
        return v
    if next(x for x in v if x) < 0:
        g = -g
    return tuple(x//g for x in v)
def reduce_row(v, basis):
    for p, w in basis:
        if v[p]:
            v = primitive(tuple(w[p]*a - v[p]*b for a,b in zip(v,w)))
    return v
def flats(rows):
    full = (1 << len(rows))-1
    layer = {0: ()}
    out = []
    while layer:
        out.append(tuple(sorted(layer)))
        nxt = {}
        for f, basis in layer.items():
            for j in indices(full ^ f):
                v = reduce_row(rows[j], basis)
                p = next(i for i,x in enumerate(v) if x)
                b = tuple(sorted(basis + ((p,v),)))
                z = sum(1 << k for k,w in enumerate(rows)
                        if not any(reduce_row(w,b)))
                nxt.setdefault(z,b)
        layer = nxt
    return out

F = mask((1,2,i) for i in range(3,7))
A = [(1,4,5), (2,4,6), (3,5,6)]
anchors = [bit(a) for a in A]
sides = {}
for d in (-1,1):
    t = [None,0,-2000,-6000,-4000,-9000,-14000+d]
    rows = []
    for i,j,k in T:
        r = [0]*7
        r[i],r[j],r[k] = t[k]-t[j],t[i]-t[k],t[j]-t[i]
        rows.append(primitive(tuple(r[3:])))
    sides[d] = flats(rows)
    print("delta",d,"/1000; full six-index flat counts by rank:",
          list(map(len,sides[d])))
print("identical labeled core flats:", sides[-1] == sides[1])

edges = list(combinations(range(3,7),2))
optional = [q for q in combinations(range(3,7),3) if q != A[2]]
cap = (1,3,3,4,4)  # available global capacities after the fixed block
pair_ok = [mask(b for b in T if len(set(a)&set(b)) >= 2) for a in T]
stats = Counter()
examples = {}
for roots in product((1,2), repeat=6):
    owners = [(r,*e) for r,e in zip(roots,edges)]
    if not all(a in owners for a in A[:2]):
        continue
    for use in product((False, True), repeat=len(optional)):
        extras = [q for q,y in zip(optional,use) if y]
        E = F | mask(owners) | anchors[2] | mask(extras)
        stats["selected core subsets"] += 1
        local = {}
        for d,levels in sides.items():
            local[d] = [set(f & E for f in layer)-{0} for layer in levels]
        todo = sorted(indices(E & ~(F | mask(A))),
                      key=lambda j: sum(bool(pair_ok[j]&a) for a in anchors))
        def visit(i, parts):
            if i < len(todo):
                j = todo[i]
                for k,b in enumerate(parts):
                    if b.bit_count() < 4 and b & ~pair_ok[j] == 0:
                        p = parts.copy()
                        p[k] |= 1 << j
                        visit(i+1,p)
                return
            sizes = sorted(b.bit_count() for b in parts)
            if any(x>y for x,y in zip(sizes,cap[-3:])):
                return
            stats["pair-compatible colorings"] += 1
            blocks = [F,*parts]
            for d,levels in local.items():
                # At most r colors in any ambient rank-r flat is precisely
                # independence of partial transversals. Intersecting every
                # ambient flat with E gives every flat of the restriction.
                for r,level in enumerate(levels):
                    ok = True
                    for f in level:
                        counts = [(f&b).bit_count() for b in blocks]
                        if sum(x>0 for x in counts)>r or 1 not in counts:
                            ok = False
                            break
                    if not ok:
                        stats[(d,"first failed rank",r)] += 1
                        break
                else:
                    stats[(d,"nice core")] += 1
                    stats[(d,"nice core sizes",tuple(sizes))] += 1
                    examples.setdefault((d,tuple(sizes)),
                                        [[T[j] for j in indices(b)] for b in blocks])
        visit(0,anchors.copy())
for k,v in stats.items():
    print(k,v)
for k,v in examples.items():
    print("example",k,v)
```
