```python
from math import comb
from fractions import Fraction
import sympy as sp

x = sp.Symbol("x")

def direct(m, n):
    # Enumerate graphic flats without using the quotient-state formulas.
    edges = []
    nv = 2
    for length in [2]*m + [3]*n:
        path = [0, *range(nv, nv+length-1), 1]
        nv += length-1
        edges.extend(zip(path, path[1:]))
    full = (1 << len(edges)) - 1
    flats = []
    for s in range(full+1):
        parent = list(range(nv))
        def find(v):
            while v != parent[v]:
                v = parent[v]
            return v
        rank = 0
        for k, (v, w) in enumerate(edges):
            if (s >> k) & 1:
                a, b = find(v), find(w)
                if a != b:
                    parent[a] = b
                    rank += 1
        if all((s >> k) & 1 or find(v) != find(w)
               for k, (v, w) in enumerate(edges)):
            flats.append((rank, s))

    flats.sort()
    ranks, masks = zip(*flats)
    idx = {s: i for i, s in enumerate(masks)}
    top = idx[full]
    assert top == len(flats)-1
    up = []
    for s in masks:
        free = full ^ s
        u = free
        row = []
        while True:
            j = idx.get(s | u)
            if j is not None:
                row.append(j)
            if not u:
                break
            u = (u-1) & free
        up.append(sorted(row))

    H = {top: [1]}
    for s in range(top-1, -1, -1):
        r = ranks[top]-ranks[s]
        h = [0]*r
        # After processing w=t, A[t] is chi^rev_st in ascending order.
        A = {t: [0]*(ranks[t]-ranks[s]+1) for t in up[s]}
        for w in up[s]:
            d = ranks[w]-ranks[s]
            mu = 1 if s == w else -sum(A[w])
            for t in up[w]:
                A[t][d] += mu
            if s == w:
                continue
            assert sum(A[w]) == 0
            prefix = 0
            for i, c in enumerate(A[w][:-1]):
                prefix += c
                reduced = (-1)**(d+1)*prefix
                for j, v in enumerate(H[w]):
                    h[i+j] += reduced*v
        H[s] = h
        if s == 0:
            mu_full = A[top][-1]

    h = H[0]
    assert h == h[::-1] and h[0] == (-1)**ranks[top]*mu_full == 2**m*3**n-2**n
    return len(flats), mu_full, h

for m, n in [(2, 2), (3, 2), (4, 2), (2, 3)]:
    nf, mu, h = direct(m, n)
    P = sp.Poly.from_list(h[::-1], x, domain=sp.ZZ)
    Q = P.sqf_part()
    chain = Q.sturm()
    def variations(vals):
        s = [1 if v > 0 else -1 for v in vals if v]
        return sum(a != b for a, b in zip(s, s[1:]))
    vm = variations([f.LC()*(-1)**f.degree() for f in chain])
    vz = variations([f.TC() for f in chain])
    print("(m,n), flats, mu, H ascending, squarefree degree, V(-inf), V(0):",
          (m, n), nf, mu, h, Q.degree(), vm, vz, flush=True)
    if vm-vz != Q.degree():
        print("COUNTEREXAMPLE directly from Definitions 2.4, 2.8 and 3.1", flush=True)
        break
    if (m, n) == (2, 2):
        d = len(h)-1
        g = []
        for i in range(d//2+1):
            g.append(h[i]-sum(c*comb(d-2*j, i-j) for j, c in enumerate(g)))
        print("gamma ascending:", g, "exact (t,G(t)):",
              [(str(t), str(sum(c*t**j for j, c in enumerate(g))))
               for t in [Fraction(-1), Fraction(-1, 8), Fraction(0)]], flush=True)
```
