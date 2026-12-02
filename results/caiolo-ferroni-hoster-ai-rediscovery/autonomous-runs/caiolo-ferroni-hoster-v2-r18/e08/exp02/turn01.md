```python
from itertools import combinations_with_replacement
from math import comb
from fractions import Fraction
from collections import Counter
import numpy as np
import sympy as sp

x = sp.Symbol("x")
names = "ABCabcXYZ"

def mask(s):
    return sum(1 << names.index(a) for a in s)

def rank_oracle(lines):
    return np.array([min(s.bit_count(), 3) - int(s in lines)
                     for s in range(512)], dtype=np.int16)

lines = {mask(s) for s in "ABC abc AbX aBX AcY aCY BcZ bCZ".split()}
oracles = (rank_oracle(lines), rank_oracle(lines | {mask("XYZ")}))
assert np.array_equal(oracles[0] - oracles[1], np.arange(512) == mask("XYZ"))

def flats(R):
    f = np.ones(R.shape, dtype=bool)
    for axis in range(R.ndim):
        v = np.moveaxis(R, axis, 0)
        step = v[1:] - v[:-1]
        assert np.all((step == 0) | (step == 1))
        np.moveaxis(f, axis, 0)[:-1] &= (step == 1)
    return f

def binomial_zeta(a, m):
    # Output at z sums over y <= z, with weight prod_i binom(z_i,y_i).
    for axis, n in enumerate(m):
        v = np.moveaxis(a, axis, 0)
        for k in range(n, 0, -1):
            for i in range(k):
                b = comb(k, i)
                v[k] += v[i] if b == 1 else b * v[i]

def dual_chow(m, R, f):
    r = int(R[m])
    layers = [f & (R == j) for j in range(r + 1)]
    assert layers[0].sum() == layers[r].sum() == 1
    # F is the bottom row of W^{-1}, W_st=(-1)^p(1+x+...+x^p).
    F = np.zeros(R.shape + (r + 1,), dtype=object)
    F[(0,) * len(m) + (0,)] = 1
    H = np.zeros(r + 1, dtype=object)
    for j, layer in enumerate(layers):
        a = np.zeros(R.shape + (j + 1,), dtype=object)
        a[layer] = F[layer, :j+1]
        binomial_zeta(a, m)
        H[r-j:] += (-1)**(r-j) * a[m]  # H = F Z(-x)
        for k in range(j+1, r+1):
            v = a[layers[k]]
            if (k-j) % 2 == 0:
                v = -v
            out = F[layers[k], :k+1]
            for i in range(k-j+1):
                out[:, i:i+j+1] += v
            F[layers[k], :k+1] = out
    assert H[-1] == 0
    h = tuple(map(int, H[:-1]))
    assert h == h[::-1]
    return h

def gamma(h):
    d = len(h)-1
    residual = list(h)
    g = []
    for i in range(d//2 + 1):
        a = residual[i]
        g.append(a)
        for j in range(d-2*i+1):
            residual[i+j] -= a * comb(d-2*i, j)
    assert not any(residual)
    return tuple(g)

def sturm(coeff):
    p = sp.Poly.from_list(list(reversed(coeff)), x, domain=sp.QQ)
    q = p.sqf_part()
    assert q.eval(0) != 0
    seq = [q, q.diff()]
    while True:
        rem = -seq[-2].rem(seq[-1])
        if rem.is_zero:
            break
        # Divide by positive content to keep the exact remainders small.
        rem = rem.clear_denoms(convert=True)[1].primitive()[1].to_field()
        seq.append(rem)
    def variations(values):
        signs = [int(sp.sign(v)) for v in values if v != 0]
        return sum(a != b for a, b in zip(signs, signs[1:]))
    left = variations([s.LC() * (-1)**s.degree() for s in seq])
    right = variations([s.eval(0) for s in seq])
    return (p.degree(), q.degree(), left, right)

def min_newton(g):
    d = len(g)-1
    c = [Fraction(a, comb(d, i)) for i, a in enumerate(g)]
    return min((c[i]**2 / (c[i-1]*c[i+1]), i) for i in range(1, d))

rows = []
for uvw in combinations_with_replacement(range(1, 5), 3):
    m = (1,)*6 + uvw
    shape = tuple(n+1 for n in m)
    z = np.indices(shape, dtype=np.int16)
    size = z.sum(axis=0)
    support = sum((z[i] < n).astype(np.int16) << i for i, n in enumerate(m))
    ranks = [size - 3 + oracle[support] for oracle in oracles]
    assert np.array_equal(ranks[0] - ranks[1], support == mask("XYZ"))
    weight = np.ones(shape, dtype=np.int64)
    for i, n in enumerate(m):
        weight *= np.array([comb(n, k) for k in range(n+1)])[z[i]]
    pair = []
    for label, R in zip(("nonP", "P"), ranks):
        r = int(R[m])
        f = flats(R)
        h = dual_chow(m, R, f)
        # Independent constant-term check: signed count of spanning subsets.
        spanning = R == r
        assert h[0] == int((weight * (1-2*((size+r) % 2)))[spanning].sum())
        g = gamma(h)
        assert all(a > 0 for a in g)
        ng, nh = sturm(g), sturm(h)
        ratio, index = min_newton(g)
        row = dict(param=uvw, label=label, r=r, g=g, ratio=ratio, i=index,
                   G_sturm=ng, H_sturm=nh, flat_types=int(f.sum()),
                   flat_count=int(weight[f].sum()))
        rows.append(row)
        pair.append(row)
        if nh[2] - nh[3] < nh[1]:
            print("COUNTEREXAMPLE", row, "H ascending:", h, flush=True)
    print(uvw, "min Newton nonP/P:",
          *(f"{float(e['ratio']):.9f}@{e['i']}" for e in pair),
          "G Sturm:", *(e["G_sturm"][2:] for e in pair), flush=True)

print("Sturm (degree,squarefree degree,V(-inf),V(0)) counts")
for key in ("G_sturm", "H_sturm"):
    print(key, sorted(Counter(e[key] for e in rows).items()))
for label in ("nonP", "P"):
    group = [e for e in rows if e["label"] == label]
    print("minimum", min(group, key=lambda e: e["ratio"]))
    print("unexpanded", group[0])
    print("largest", group[-1])
diffs = [(a["ratio"] - b["ratio"], a["param"]) for a,b in zip(rows[::2], rows[1::2])]
print("nonP minus P: signs", Counter((d > 0)-(d < 0) for d,_ in diffs))
print("difference extrema", min(diffs), max(diffs))
```
