```python
from functools import cache
from itertools import product
from collections import Counter

C = range(4)

@cache
def rail_paths(p, q, j):
    allowed = set(C) - {p, q}
    if j == 0:
        return {(a, a): (a,) for a in allowed}
    return {(a, c): path + (c,)
            for (a, b), path in rail_paths(p, q, j-1).items()
            for c in allowed if b != c}

@cache
def fan_paths(w, d):
    if d == 1:
        return {(a, b, a, b): (a, b) for a, b in product(C, repeat=2)}
    return {(a, b, y, z): path + (z,)
            for (a, b, x, y), path in fan_paths(w, d-1).items()
            for z in C if len({x, w, z}) == 3}

for p, q in product(C, repeat=2):
    assert rail_paths(p, q, 2).keys() == rail_paths(p, q, 4).keys()
    for j in (2, 3):
        assert set(rail_paths(p, q, j)) == {
            (a, b) for a, b in product(C, repeat=2)
            if not ({p, q} & {a, b}) and (p == q or (a == b) == (j % 2 == 0))}
for w in C:
    assert fan_paths(w, 5).keys() == fan_paths(w, 6).keys()

O = tuple(product(C, repeat=3))  # junction, preceding outer neighbor, following one

@cache
def arcs(u, w, d):
    return {i: tuple(h for h in O if (i[0], i[2], h[1], h[0]) in fan_paths(w, d))
            if len({u, w, i[1], i[2]}) >= 3 else () for i in O}

@cache
def witness(s, t):
    IQ, QI, IY, YZ, ZI = (arcs(*args) for args in
        ((0, 2, s), (2, 0, t), (0, 1, s), (1, 2, t), (2, 0, s)))
    return next((i, q, y, z) for i in O for q in IQ[i] if i in QI[q]
                for y in IY[i] for z in YZ[y] if i in ZI[z])

inner = (((0,3), (2,3), (1,3), (2,1)),
         ((1,3), (0,3), (2,1), (0,2)))

def check_graph(m, s, t, k, reverse):
    template = inner[m % 2]
    rename = [template[r][0] for r in (0,2,3)]
    rename.append(next(c for c in C if c not in rename))
    outer = [tuple(rename[c] for c in state) for state in witness(s,t)]
    roles = [0,1]*(k-1) + [0,2,3]
    col, faces, rim = [], [], []
    def new(c):
        col.append(c)
        return len(col)-1
    def guard(a,b,c):
        used = {col[a],col[b],col[c]}
        assert len(used) == 3
        g = new(next(x for x in C if x not in used))
        faces.extend(((a,b,g),(b,c,g),(c,a,g)))

    H = new(0)
    U = [new(template[r][0]) for r in roles]
    V = [new(template[r][1]) for r in roles]
    B = [new(outer[r][0]) for r in roles]
    for i, r in enumerate(roles):
        h = (i+1) % len(roles)
        j, d = m + i%2, (t if i%2 else s)
        guard(U[i], U[h], V[i])
        faces.append((U[i],U[h],B[i]))
        p,q,a,b = H,U[h],V[i],V[h]
        if reverse:
            p,q,a,b = a,b,p,q
        colors = rail_paths(col[p],col[q],j)[col[a],col[b]]
        rail = [a] + [new(c) for c in colors[1:-1]] + [b]
        for x,y in zip(rail,rail[1:]):
            guard(p,x,y)
            guard(q,x,y)
        key = (col[B[i]],outer[r][2],outer[roles[h]][1],col[B[h]])
        colors = fan_paths(col[U[h]],d)[key]
        path = [B[i]] + [new(c) for c in colors[1:-1]] + [B[h]]
        rim.extend(path[:-1])
        faces.extend((U[h],x,y) for x,y in zip(path,path[1:]))

    # Reconstruct open neighborhoods from the actual bounded triangular faces.
    N = [set() for _ in col]
    inc = Counter()
    for a,b,c in faces:
        assert len({a,b,c}) == 3
        for x,y in ((a,b),(b,c),(c,a)):
            inc[tuple(sorted((x,y)))] += 1
            N[x].add(y)
            N[y].add(x)
    boundary = {tuple(sorted(e)) for e in zip(rim,rim[1:]+rim[:1])}
    assert len(set(rim)) == len(rim) and len(col)-len(inc)+len(faces) == 1
    assert {e for e in inc if inc[e] == 1} == boundary and max(inc.values()) == 2
    seen = [len({col[x] for x in ns}) for ns in N]
    assert all(v >= min(3,len(ns)) for v,ns in zip(seen,N))
    return len(col), len(inc), len(faces), min(seen)

stats = [check_graph(*args) for args in product(
    (2,3,4,5), range(1,7), range(1,7), (1,2,4), (False,True))]
print("Full graphs checked:",len(stats),"total open neighborhoods:",sum(x[0] for x in stats))
print("Vertex range:",min(x[0] for x in stats),max(x[0] for x in stats),
      "minimum colors seen:",min(x[3] for x in stats))
print("m=2,s=t=1,k=1 (V,E,bounded faces,min seen):",check_graph(2,1,1,1,False))
print("Normalized I,Q,Y,Z junction triples for s=t=1:",witness(1,1))
```
