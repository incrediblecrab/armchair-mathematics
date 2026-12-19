```python
from collections import Counter
from math import lcm
import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import connected_components
from sympy.combinatorics import Permutation, PermutationGroup

def screen(name, E, gens, conj, power3, order):
    N = len(E)
    ids = {x.tobytes(): i for i, x in enumerate(E)}
    assert len(ids) == N
    edges = np.empty((N, len(gens)), dtype=np.int32)
    for j, g in enumerate(gens):
        for lo in range(0, N, 8192):
            a = conj(g, E[lo:lo+8192])
            edges[lo:lo+len(a), j] = [ids[x.tobytes()] for x in a]
    graph = csr_matrix((np.ones(edges.size, dtype=bool), edges.ravel(),
                        np.arange(0, edges.size+1, len(gens), dtype=np.int32)),
                       shape=(N, N))
    nc, labels = connected_components(graph, directed=True, connection="strong")
    sizes = np.bincount(labels)
    reps = np.unique(labels, return_index=True)[1]
    small = Counter()
    cube_actions = Counter()
    for i, idx in enumerate(reps):
        s = int(sizes[i])
        if s > 512:
            continue
        x = E[idx]
        o = order(x)
        if o != 1 and s <= 128:
            cube_actions[o, s] += 1
        if o == 3 or o % 3:
            continue
        z = power3(x)
        d = int(sizes[labels[ids[z.tobytes()]]])
        small[o, s, d] += 1
        if s == 4*d:
            C = E[labels == i]
            row = {conj(y, x[None])[0].tobytes() for y in C}
            print("FIBER FOUR", name, "order,degree,row,required", o, d, len(row), s,
                  "representative", x.tolist(), flush=True)
    print(name, "|G|", N, "#classes", nc, "min nonidentity class",
          min(sizes[sizes > 1]), "nontrivial classes of degree <=128 (order,size):",
          dict(sorted(cube_actions.items())), "eligible (order,size,cube size):",
          dict(sorted(small.items())), flush=True)

def perm(n, *cycles):
    p = list(range(n))
    for cyc in cycles:
        for a,b in zip(cyc, cyc[1:]+cyc[:1]):
            p[a-1] = b-1
    return Permutation(p)

def perm_screen(name, G, expected):
    got = G.order()
    if got != expected:
        print("NOT SCREENED", name, "generator order", got, "expected", expected, flush=True)
        return
    n = G.degree
    gs = []
    sofar = 1
    for g in G.generators:
        H = PermutationGroup(gs+[g])
        h = H.order()
        if h > sofar:
            gs.append(g)
            sofar = h
        if h == expected:
            break
    assert sofar == expected
    E = np.arange(n, dtype=np.uint8)[None, :]
    for level in reversed(G.basic_transversals):
        L = np.array([t.array_form for t in level.values()], dtype=np.uint8)
        E = np.concatenate([t[E] for t in L])
    assert len(E) == expected
    def order(x):
        seen = set()
        o = 1
        for i in range(n):
            if i not in seen:
                j,k = i,0
                while j not in seen:
                    seen.add(j)
                    j,k = int(x[j]), k+1
                o = lcm(o,k)
        return o
    screen(name, E, [np.array(g.array_form, dtype=np.uint8) for g in gs],
           lambda g,a: g[a[:,np.argsort(g)]], lambda x: x[x[x]], order)

def mathieu(n):
    return [perm(n, tuple(range(1,12))), perm(n, (3,7,11,8), (4,10,5,6))]

perm_screen("M11", PermutationGroup(mathieu(11)), 7920)
perm_screen("M12", PermutationGroup(mathieu(12)+[
    perm(12,(1,12),(2,11),(3,6),(4,8),(5,9),(7,10))]), 95040)
M23 = PermutationGroup([
    perm(23, tuple(range(1,24))),
    perm(23,(3,17,10,7,9),(4,13,14,19,5),(8,18,11,12,23),(15,20,22,21,16))])
if M23.order() == 10200960:
    perm_screen("M22", M23.stabilizer(22), 443520)
else:
    print("M22 NOT SCREENED: ambient generator order", M23.order(), flush=True)

def janko():
    N = 175560
    eye = np.eye(7, dtype=np.uint8)
    X = np.roll(eye, 1, axis=1)
    Y = (np.array([
        [-3,2,-1,-1,-3,-1,-3],
        [-2,1,1,3,1,3,3],
        [-1,-1,-3,-1,-3,-3,2],
        [-1,-3,-1,-3,-3,2,-1],
        [-3,-1,-3,-3,2,-1,-1],
        [1,3,3,-2,1,1,3],
        [3,3,-2,1,1,3,1]]) % 11).astype(np.uint8)
    def mul(a,b):
        return ((a.astype(np.int16) @ b.astype(np.int16)) % 11).astype(np.uint8)
    seen = {eye.tobytes(): None}
    layer = list(seen)
    while layer:
        a = np.frombuffer(b"".join(layer), dtype=np.uint8).reshape(-1,7,7)
        layer = []
        for g in (X,Y):
            for h in mul(a,g):
                k = h.tobytes()
                if k not in seen:
                    seen[k] = None
                    layer.append(k)
        if len(seen) > N:
            print("J1 NOT SCREENED: generators exceed expected order", flush=True)
            return
    if len(seen) != N:
        print("J1 NOT SCREENED: generator order", len(seen), flush=True)
        return
    E = np.frombuffer(b"".join(seen), dtype=np.uint8).reshape(-1,7,7)
    del seen
    def power(x,n):
        z = eye
        while n:
            if n&1:
                z = mul(z,x)
            x = mul(x,x)
            n //= 2
        return z
    def order(x):
        o = N
        for p in (2,3,5,7,11,19):
            while o%p == 0 and np.array_equal(power(x,o//p),eye):
                o //= p
        assert np.array_equal(power(x,o),eye)
        return o
    invs = {g.tobytes(): power(g,N-1) for g in (X,Y)}
    def conj(g,a):
        h = invs.get(g.tobytes())
        if h is None:
            h = power(g,N-1)
        return mul(mul(g,a),h)
    screen("J1", E, (X,Y), conj, lambda x: mul(mul(x,x),x), order)

janko()
q = 8
s = q*q*(q*q+1)*(q-1)
print("Sz(8) order", s, "mod 3", s%3, "(no A4 section)")
```
