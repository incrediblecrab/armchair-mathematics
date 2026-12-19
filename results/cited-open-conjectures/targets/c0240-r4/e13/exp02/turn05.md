```python
from itertools import combinations, combinations_with_replacement, product
from math import gcd
from collections import Counter

def orient(v):
    return v if next(x for x in v if x) > 0 else tuple(-x for x in v)

def sub(x, y):
    return tuple(a-b for a,b in zip(x,y))

def cross(x, y):
    a,b,c = x
    d,e,f = y
    return b*f-c*e, c*d-a*f, a*e-b*d

def signature(h, kind, m, a, b, omit):
    if h == 4:
        d = (0,m,2*m,3*m,*(1+i*m for i in range(4) if i != omit),a,a+2*m)
    elif kind == "3222":
        d = (0,m,2*m,1,1+m,a,a+m,b+m,b+2*m)
    else:
        d = (0,m,2*m,1,1+m,1+2*m,a,a+m,b)
    raw = bytes((x+y+z)%(h*m) for x,y,z in combinations_with_replacement(d,3))
    lab = bytes(dict.fromkeys(raw))
    return raw.translate(bytes.maketrans(lab,bytes(range(len(lab)))))

for h in (4,3):
    centers = [(0,0,0),(1,0,0),(0,1,0)]
    if h == 3:
        centers.append((0,0,1))
    triples = sorted({tuple(map(sum,zip(*t))) for t in combinations_with_replacement(centers,3)})
    rows = sorted({orient(sub(x,y)) for x,y in combinations(triples,2)})
    forbidden = {rows.index(orient(sub(x,y))) for x,y in combinations(centers,2)}
    prim = [tuple(x//gcd(*v) for x in v) for v in rows]

    # A key records every row with m | row.(1,a,b), and its carry modulo h.
    def key_at(m,a,b):
        return tuple((j,z//m % h) for j,(u,v,w) in enumerate(rows)
                     if (z:=u+v*a+w*b)%m == 0)

    def rank(key):
        if not key:
            return 0
        p = prim[key[0][0]]
        q = next((prim[j] for j,k in key if prim[j] != p),None)
        if q is None:
            return 1
        x,y,z = cross(p,q)
        return 2 if all(x*u+y*v+z*w == 0 for (j,k) in key for u,v,w in [rows[j]]) else 3

    possible = {():0}
    for p in set(prim):
        js = [(j,gcd(*v)) for j,v in enumerate(rows) if prim[j] == p]
        t0 = gcd(*p[1:])
        if not t0:
            continue
        # p.(1,a,b)/m = R/g in lowest terms. Only R modulo hg matters.
        for g in range(1,max(t for j,t in js)+1):
            for R in range(h*g):
                if gcd(R,g) != 1 or gcd(R,h*g,t0) != 1:
                    continue
                key = tuple((j,(R*(t//g))%h) for j,t in js if t%g == 0)
                if key and all(j not in forbidden for j,k in key):
                    possible[key] = 1

    normals = {orient(n) for x,y in combinations(rows,2) if any(n:=cross(x,y))}
    if h == 4:
        # Two independent active rows force m to divide a nonzero 2x2 minor.
        print("432 rank-two cutoff",max(abs(z) for x,y,z in normals))
    else:
        planes = [(q,u,v) for q,u,v in normals if q]
        maxdet = max(abs(q*x+u*y+v*z) for q,u,v in normals for x,y,z in rows)
        parallel = max(max(abs(u),abs(v)) for q,u,v in normals if q == 0)
        print("3-fiber determinant bounds: triple, parallel projections, projected pair",
              maxdet,parallel,max(q for q,u,v in planes))
        assert maxdet == 27 and parallel <= 9 and max(q for q,u,v in planes) == 9
        # For two independent active rows with cross product (q,u,v), q>0,
        # Cramer's rule gives qa=u+mA, qb=v+mB. Do not divide the normal
        # by its gcd: that could lose solutions at composite m.
        for q,u,v in planes:
            active_plane = [(j,y,z) for j,(x,y,z) in enumerate(rows) if q*x+u*y+v*z == 0]
            for A,B in product(range(h*q),repeat=2):
                s = next((s for s in range(q) if (s*A+u)%q == (s*B+v)%q == 0),None)
                if s is None:
                    continue
                key = tuple((j,t//q % h) for j,y,z in active_plane if (t:=y*A+z*B)%q == 0)
                if any(j in forbidden for j,k in key) or rank(key) != 2:
                    continue
                # Off-plane rows cannot be active: m would divide their
                # nonzero determinant of absolute value <=27.
                m = 28+(s-28)%q
                a,b = ((m*A+u)//q)%(h*m),((m*B+v)//q)%(h*m)
                assert key_at(m,a,b) == key
                possible[key] = 2

    realized = {}
    phases = list(product(range(h),range(h) if h == 3 else (0,)))
    for m in range(28,37):
        for a in range(2,m):
            for b in (range(2,m) if h == 3 else (0,)):
                if a == b:
                    continue
                raw = key_at(m,a,b)
                for i,l in phases:
                    key = tuple((j,(k+rows[j][1]*i+rows[j][2]*l)%h) for j,k in raw)
                    realized.setdefault(key,(m,a+m*i,b+m*l))
    assert set(realized) == set(possible), (h,len(realized),len(possible))
    assert all(rank(k) == r for k,r in possible.items())
    print("h",h,"all large-m coarse types by rank",dict(sorted(Counter(possible.values()).items())),
          "all realized at 28..36",len(realized),"missing",len(set(possible)-set(realized)))
    for kind in (("432",) if h == 4 else ("3222","3321")):
        sigs = {signature(h,kind,m,a,b,e) for m,a,b in realized.values()
                for e in ((0,3) if h == 4 else (0,))}
        print(kind,"distinct labeled triple-sum signatures covering every m>=28",len(sigs),flush=True)
```
