```python
from itertools import product
import networkx as nx
import sympy as sp

def check(b, q, h, z):
    # The central edge joins two copies of U: a height-h b-ary tree
    # missing the all-zero leaf. Side 0 contains the original root.
    s = (0,) * h
    U = [w for d in range(h + 1) for w in product(range(b), repeat=d) if w != s]
    t = U.index(s[:-1])
    core = [(i, w) for i in range(2) for w in U]
    G = nx.Graph()
    G.add_edge((0, ()), (1, ()))
    for i, w in core:
        if w:
            G.add_edge((i, w[:-1]), (i, w))
    extra, parents = [], []
    for p, w in enumerate(U):
        if len(w) == h and 1 <= w[0] < q:
            for j in range(b):
                e = (0, w + (j,))
                G.add_edge((0, w), e)
                extra.append(e)
                parents.append(p)
    assert len(extra) == (q - 1)*b**h

    def distance_matrix(H, order):
        ds = dict(nx.all_pairs_shortest_path_length(H))
        return sp.Matrix([[ds[i][j] for j in order] for i in order])

    def restored(i):
        H = G.copy()
        H.add_edge((i, s[:-1]), (i, s))
        assert nx.is_tree(H) and max(dict(H.degree()).values()) == b + 1
        assert len(H) == (b + 1)*(b**h - 1)//(b - 1) + q*b**h
        return H, distance_matrix(H, core + extra + [(i, s)])

    C, DC = restored(0)
    T, DT = restored(1)
    bfs = nx.Graph()
    child = 1
    for p in range(len(C)):
        for _ in range(b + int(p == 0)):
            if child < len(C):
                bfs.add_edge(p, child)
                child += 1
    assert nx.is_isomorphic(C, bfs)
    m, r = len(core), len(U)
    B = DC[:m, :m]
    K = B[:r, r:] - B[:r, :r]
    L = sp.zeros(r)
    for i, w in enumerate(U):
        if w:
            j = U.index(w[:-1])
            L[i,i] += 1
            L[j,j] += 1
            L[i,j] -= 1
            L[j,i] -= 1
    precision = L/2
    precision[0,0] += 1
    assert K*precision == sp.eye(r)

    R = (z*sp.eye(m) - B).inv()
    def effective(D):
        Y = D[:m, m:]
        return D[m:, m:] + Y.T*R*Y
    diff = effective(DT) - effective(DC)
    e_t = sp.eye(r)[:, t]
    gain = z*(sp.eye(r) + z*precision).inv()*e_t
    predicted = sp.zeros(len(extra) + 1)
    for j, p in enumerate(parents):
        predicted[j,-1] = predicted[-1,j] = gain[p]
    assert diff == predicted and min(gain) > 0
    print((b,q,h), "n", len(C), "extra leaves", len(extra),
          "distinct effective gains", sorted({gain[p] for p in parents}))

    if (b,q,h) == (2,2,2):
        S = DC[:-1,:-1]
        assert S == DT[:-1,:-1]
        x = S*sp.ones(S.rows, 1)
        Dx = S*x
        upper = max(v/w for v,w in zip(Dx,x))
        while upper >= z:
            x, Dx = Dx, S*Dx
            upper = max(v/w for v,w in zip(Dx,x))
        print("rational separator", z, "common-core Perron upper bound", upper)
        R0 = (z*sp.eye(S.rows) - S).inv()
        for name, D in [('C',DC), ('T',DT)]:
            w = D[:-1,-1]
            print(name, "exact scalar Schur complement", z - (w.T*R0*w)[0])

for args in [(2,1,2,100), (2,2,1,50), (2,2,2,sp.Rational(117,2)),
             (2,2,3,300), (3,3,2,500)]:
    check(*args)
```
