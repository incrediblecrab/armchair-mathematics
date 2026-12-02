```python
from itertools import combinations, product
from math import comb
from fractions import Fraction
import numpy as np
import sympy as sp

t = sp.Symbol("t")
triples = ["123", "456", "157", "247", "168", "348", "269", "359"]

def geometry(k):
    X = np.indices((k+1,)*9, dtype=np.int16).reshape(9, -1).T.copy()
    total = X.sum(axis=1, dtype=np.int16)
    idx = np.arange(len(X))
    def ranks(pappus):
        lines = [frozenset(int(c)-1 for c in s)
                 for s in triples + (["789"] if pappus else [])]
        lines += [frozenset(p) for p in combinations(range(9), 2)
                  if not any(set(p) <= l for l in lines)]
        R = np.minimum(total, 3*k)
        for i in range(9):
            R = np.minimum(R, k + total - X[:, i])
        for l in lines:
            R = np.minimum(R, 2*k + total - X[:, sorted(l)].sum(axis=1, dtype=np.int16))
        return R

    # Capping an occupancy at k preserves rank: each independent set
    # in the union uses at most k members of that block.
    RN, RP = ranks(False), ranks(True)
    assert np.array_equal(RP, np.minimum(RN, 2*k + X[:, :6].sum(axis=1)))
    for name, R in [("N", RN), ("P", RP)]:
        flat = np.ones(len(X), dtype=bool)
        for i in range(9):
            q = idx[X[:, i] < k]
            flat[q] &= R[q + (k+1)**(8-i)] > R[q]
        V = X[flat]
        full = V == k
        mask = full @ (1 << np.arange(9))
        loose = (V * ~full).sum(axis=1)
        keys, first, groups = np.unique(32*mask + loose, return_index=True, return_inverse=True)
        groups = groups.reshape(-1)
        rank = R[flat][first].astype(int).tolist()
        assert np.array_equal(np.array(rank)[groups], R[flat])
        order = sorted(range(len(keys)), key=rank.__getitem__)

        # For a flat, every minimizing base flat contains all full blocks
        # (their actual size is >k), and none of the partial blocks (by
        # flatness). Its partial elements therefore all restrict to coloops.
        # The lower interval depends only on the full-block set and loose count.
        rows = []
        for v in V[first]:
            take = np.all(V <= v, axis=1)
            rows.append((v.tolist(), V[take].T.copy(), groups[take]))
        assert keys[order[0]] == 0 and keys[order[-1]] == 32*511
        print("geometry", k, name, "flat occupancy types", len(V),
              "lower-interval classes", len(keys), flush=True)
        yield name, (rank, order, rows)

def gamma(k, abc, data):
    rank, order, rows = data
    n = [k+a for a in abc for _ in range(3)]
    weights = np.zeros((9,k+1,k+1), dtype=object)
    for i in range(9):
        for v in range(k+1):
            for u in range(v+1):
                weights[i,v,u] = (1 if u == k else comb(n[i] if v == k else v, u))
    F = {}
    for j in order:
        v, sub, group = rows[j]
        w = np.ones(len(group), dtype=object)
        for i in range(9):
            if v[i]:
                w *= weights[i,v[i],sub[i]]
        counts = np.zeros(len(rows), dtype=object)
        np.add.at(counts, group, w)
        assert counts[j] == 1
        if rank[j] == 0:
            F[j] = [1]
            continue
        r = rank[j]
        f = [0]*(r+1)
        for i in np.flatnonzero(counts):
            if i == j:
                continue
            d = r-rank[i]
            assert d > 0
            c = int(counts[i]) * (-1 if d % 2 == 0 else 1)
            for h, z in enumerate(F[i]):
                p = c*z
                for e in range(h,h+d+1):
                    f[e] += p
        F[j] = f

    # Last row is the top. F=B^{-1}; convolve it on the right with Z.
    H = [0]*(r+1)
    for i in np.flatnonzero(counts):
        d = r-rank[i]
        c = int(counts[i]) * (-1)**d
        for h,z in enumerate(F[i]):
            H[h+d] += c*z
    assert H.pop() == 0 and H == H[::-1]
    rem = H[:]
    G = []
    for h in range((r-1)//2+1):
        z = rem[h]
        G.append(z)
        for e in range(r-2*h):
            rem[h+e] -= z * comb(r-1-2*h,e)
    assert not any(rem)
    return tuple(G)

def variations(signs):
    s = [a for a in signs if a]
    return sum(a != b for a,b in zip(s,s[1:]))

def sturm(g):
    p = sp.Poly.from_list(list(reversed(g)), t, domain=sp.QQ)
    s = p.sqf_part().sturm()
    return (p.sqf_part().degree(),
            variations([sp.sign(q.LC())*(-1)**q.degree() for q in s]),
            variations([sp.sign(q.eval(0)) for q in s]),
            variations([sp.sign(q.LC()) for q in s]))

sweep = list(product((1,8,64), repeat=3))
g2, ratios = {}, {}
for name, data in geometry(2):
    for abc in sweep:
        g = gamma(2, abc, data)
        g2[name,abc] = g
        ratios[name,abc] = Fraction(4*g[0]*g[2],g[1]**2)
    lo = min(sweep, key=lambda a: ratios[name,a])
    hi = max(sweep, key=lambda a: ratios[name,a])
    print("k=2", name, "min", lo, ratios[name,lo], "max", hi, ratios[name,hi],
          "max G", g2[name,hi], flush=True)

for a,b,c in sweep:
    assert g2["P",(a,b,c)] == g2["P",tuple(sorted((a,b,c)))]
    assert g2["N",(a,b,c)] == g2["N",(b,a,c)]
deltas = {a: ratios["P",a]-ratios["N",a] for a in sweep}
print("k=2 P-N signs (-,0,+)", [sum((int(d>0)-int(d<0)) == s for d in deltas.values())
                                  for s in (-1,0,1)])
for a in dict.fromkeys([(1,1,1),(1,8,64),(64,8,1),
                         min(deltas,key=deltas.get),max(deltas,key=deltas.get)]):
    print("matched", a, [(name,g2[name,a],str(ratios[name,a])) for name in ("N","P")])
print("k=2 all positive coefficients:", all(min(g)>0 for g in g2.values()),
      "ratios >= 1:", [(key,str(q)) for key,q in ratios.items() if q>=1], flush=True)

for name, data in geometry(3):
    for abc in [(1,1,1),(1,8,64),(64,8,1)]:
        g = gamma(3,abc,data)
        print("k=3", name, abc, "G",g,"(sqf degree,V(-inf),V(0),V(+inf))",sturm(g), flush=True)
```
