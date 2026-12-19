```python
from fractions import Fraction as F
from itertools import product
from math import gcd
from operator import itemgetter
from collections import Counter

def tab(g):
    return g + bytes(range(len(g), 256))

def powers(g):
    x = bytes(range(len(g)))
    out = [x]
    t = tab(g)
    while (x := x.translate(t)) != out[0]:
        out.append(x)
    return out

def matrix_action(q, e):
    # Field of matrix entries: F_q for PSL, F_(q^2) for PSU.
    p, mod = {
        (2, 1): (2, [0]), (4, 1): (2, [1, 1]),
        (3, -1): (3, [1, 0]), (4, -1): (2, [1, 1, 0, 0]),
        (5, -1): (5, [3, 0])
    }[q, e]
    m = len(mod)
    Q = p**m
    v = [tuple(x // p**i % p for i in range(m)) for x in range(Q)]
    def enc(a):
        return sum((c % p)*p**i for i, c in enumerate(a))
    def mult(a, b):
        w = [0]*(2*m-1)
        for i in range(m):
            for j in range(m):
                w[i+j] += a[i]*b[j]
        for k in range(2*m-2, m-1, -1):
            for j in range(m):
                w[k-m+j] -= w[k]*mod[j]
        return enc(w[:m])
    A = [[enc(x+y for x, y in zip(a, b)) for b in v] for a in v]
    M = [[mult(a,b) for b in v] for a in v]
    neg = [a.index(0) for a in A]
    inv = [None] + [M[i].index(1) for i in range(1,Q)]
    def fp(x,n):
        z = 1
        for _ in range(n):
            z = M[z][x]
        return z
    bar = [fp(x,q) for x in range(Q)]
    pts = ([(1,x,y) for x in range(Q) for y in range(Q)] +
           [(0,1,x) for x in range(Q)] + [(0,0,1)])
    if e == -1:
        pts = [(x,y,z) for x,y,z in pts if
               A[A[M[x][bar[z]]][M[z][bar[x]]]][M[y][bar[y]]] == 0]
    idx = {x:i for i,x in enumerate(pts)}
    def perm(rows):
        out = []
        for x,y,z in pts:
            w = tuple(A[A[M[a][x]][M[b][y]]][M[c][z]] for a,b,c in rows)
            s = inv[next(t for t in w if t)]
            out.append(idx[tuple(M[s][t] for t in w)])
        return bytes(out)
    basis = [p**i for i in range(m)]
    if e == 1:
        mats = [((0,0,1),(1,0,0),(0,1,0))]
        mats += [((1,a,0),(0,1,0),(0,0,1)) for a in basis]
    else:
        mats = [((0,0,1),(0,neg[1],0),(1,0,0))]
        for a in [0] + basis:
            bs = [b for b in range(Q) if A[b][bar[b]] == neg[M[a][bar[a]]]]
            for b in (bs[:1] if a else bs[1:]):
                mats.append(((1,neg[bar[a]],b),(0,1,a),(0,0,1)))
    return list(map(perm,mats))

def catalogue(gens, expected, singer=None):
    I = bytes(range(len(gens[0])))
    tabs = list(map(tab,gens))
    elements, seen = [I], {I}
    for x in elements:
        for t in tabs:
            y = x.translate(t)
            if y not in seen:
                seen.add(y)
                elements.append(y)
    assert len(elements) == expected
    del seen
    conj = [(itemgetter(*s),tab(bytes(s.index(j) for j in I))) for s in gens]
    ids, reps, sizes = {}, [], []
    for x in elements:
        if x in ids:
            continue
        i = len(reps)
        reps.append(x)
        orbit = [x]
        ids[x] = i
        for y in orbit:
            for reindex,t in conj:
                z = bytes(reindex(y)).translate(t)
                if z not in ids:
                    ids[z] = i
                    orbit.append(z)
        sizes.append(len(orbit))
    assert sum(sizes) == expected
    ps = [[ids[y] for y in powers(x)] for x in reps]
    orders = list(map(len,ps))
    cent = [expected//s for s in sizes]
    if singer is not None:
        t = reps[orders.index(singer)]
        pt = list(map(tab,powers(t)[1:]))
        hits = Counter()
        for x in elements:
            i = ids[x]
            if (3*singer) % orders[i] == 0:
                xt = t.translate(tab(x))
                if any(x.translate(y) == xt for y in pt):
                    hits[i] += 1
        assert sum(hits.values()) == 3*singer
        missed = sum(s for i,s in enumerate(sizes) if i not in hits)
        print("  Singer normalizer:", sum(hits.values()), "elements;",
              missed, "/", expected, "derange =", F(missed,expected))
    return sizes,cent,orders,ps

def fusion(H,G):
    hs,hc,ho,hp = H
    gs,gc,go,gp = G
    h,g = sum(hs),sum(gs)
    ans = set()
    choices = [[j for j in range(len(gs)) if go[j]==o and gc[j]%c==0]
               for o,c in zip(ho,hc)]
    for f in product(*choices):
        if any(f[a] != gp[f[i]][k] for i,row in enumerate(hp)
               for k,a in enumerate(row)):
            continue
        intersections = Counter()
        for j,s in zip(f,hs):
            intersections[j] += s
        # A nonidentity element cannot fix all cosets of a proper
        # subgroup in a simple group. Fixed cosets = |C_G|*|H cap class|/|H|.
        if any((n*gc[j])%h or (j and n*gc[j]>=g)
               for j,n in intersections.items()):
            continue
        missing = tuple(sorted((go[j],gc[j]) for j in range(len(gs))
                               if j not in intersections))
        ans.add((sum((F(1,c) for _,c in missing),F(0)), missing))
    assert ans
    for delta,missing in sorted(ans):
        print("  H order",h,"delta",delta,"missing (order,centralizer):",
              dict(Counter(missing)))

A7 = catalogue([bytes([1,2,3,4,5,6,0]),bytes([1,2,0,3,4,5,6])],2520)
for q,e in [(2,1),(4,1),(3,-1),(4,-1),(5,-1)]:
    d = gcd(3,q-e)
    N = (q*q+e*q+1)//d
    size = q**3*(q*q-1)*(q**3-e)//d
    print(("PSL" if e==1 else "PSU"),3,q,"order",size,"N",N,flush=True)
    G = catalogue(matrix_action(q,e),size,N)
    if (q,e)==(2,1):
        L27 = G
    if (q,e) in [(4,1),(3,-1),(5,-1)]:
        fusion(L27,G)
    if (q,e)==(5,-1):
        fusion(A7,G)

print("Small-parameter (2,1)-torus counts for Singer normalizers:")
for q,e in product([2,3,4,5],[1,-1]):
    if (q,e)==(2,-1):
        continue
    d = gcd(3,q-e)
    N = (q*q+e*q+1)//d
    M,B = (q*q-1)//d,(q-e)//d
    C = gcd(M,3*N)
    R = M-B-C+gcd(B,C)
    print(q,e,"M,B,C,R =",M,B,C,R,"witness mass =",F(R,2*M))
```
