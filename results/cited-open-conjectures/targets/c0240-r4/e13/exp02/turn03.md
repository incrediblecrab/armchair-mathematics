```python
from itertools import combinations, combinations_with_replacement, product
from math import gcd

def orient(v):
    return v if next(x for x in v if x) > 0 else tuple(-x for x in v)

def det2(x, y):
    return x[0]*y[1] - x[1]*y[0]

def det3(x, y, z):
    return (x[0]*det2(y[1:], z[1:]) - y[0]*det2(x[1:], z[1:])
            + z[0]*det2(x[1:], y[1:]))

for h, dim in ((4, 2), (3, 3)):
    centers = [(0,)*dim] + [tuple(int(i == j) for j in range(dim)) for i in range(dim)]
    sums = {tuple(map(sum, zip(*tr))) for tr in combinations_with_replacement(centers, 3)}
    rows = sorted({orient(tuple(a-b for a,b in zip(x,y))) for x,y in combinations(sums,2)})
    forbidden = {orient(tuple(a-b for a,b in zip(x,y))) for x,y in combinations(centers,2)}
    directions = {}
    for j,row in enumerate(rows):
        t = gcd(*row)
        p = tuple(x//t for x in row)
        directions.setdefault(p, []).append((j,t))

    if dim == 3:
        K = max(abs(det3(*q)) for q in combinations(rows,3))
        J = max(abs(det2(x[1:], y[1:])) for x,y in combinations(rows,2))
        singular_bound = max(
            (abs(x[0]*y[j]-y[0]*x[j])
             for x,y in combinations(rows,2) if det2(x[1:],y[1:]) == 0
             for j in (1,2)), default=0)
        print("rank-two transfer: max triple determinant", K,
              "max projected pair determinant", J,
              "max elimination minor for parallel projections", singular_bound,
              "representative m interval", (K+1,K+J))
    else:
        K = max(abs(det2(*q)) for q in combinations(rows,2))
        print("two-variable full-rank determinant bound", K)

    # In rank one, the primitive linear form divided by m equals r/g mod h.
    # Record the full coarse collision type, including every integral carry mod h.
    possible = {(): ("generic",)}
    for p, multiples in directions.items():
        tail_gcd = gcd(*p[1:])
        if not tail_gcd:
            continue
        for g in range(1, max(t for j,t in multiples)+1):
            for r in range(h*g):
                if gcd(r,g) != 1 or gcd(r,h*g,tail_gcd) != 1:
                    continue
                key = tuple((j, (t//g*r)%h) for j,t in multiples if t%g == 0)
                if key and all(rows[j] not in forbidden for j,k in key):
                    possible[key] = (p,r,g)
    first, large = {}, {}
    for m in range(3 if dim == 2 else 4, 37):
        for base in product(range(2,m), repeat=dim-1):
            if len(set(base)) != len(base):
                continue
            raw = [(j, (row[0]+sum(c*a for c,a in zip(row[1:],base)))//m)
                   for j,row in enumerate(rows)
                   if (row[0]+sum(c*a for c,a in zip(row[1:],base)))%m == 0]
            if raw:
                dirs = {tuple(x//gcd(*rows[j]) for x in rows[j]) for j,k in raw}
                if len(dirs) != 1:
                    continue
            for phase in product(range(h), repeat=dim-1):
                key = tuple((j,(k+sum(c*s for c,s in zip(rows[j][1:],phase)))%h)
                            for j,k in raw)
                assert key in possible, (h,m,base,key)
                rep = (m, *(a+m*s for a,s in zip(base,phase)))
                first.setdefault(key,rep)
                if m >= 28:
                    large.setdefault(key,rep)
    missing = [v for k,v in possible.items() if k not in first]
    print("h",h,"coarse rows",len(rows),"rank 0/1 possible types",len(possible),
          "realized through m=36",len(first),"realized at m=28..36",len(large),
          "latest first realization",max(rep[0] for rep in first.values()),
          "missing",len(missing),"examples",missing[:12],flush=True)
```
