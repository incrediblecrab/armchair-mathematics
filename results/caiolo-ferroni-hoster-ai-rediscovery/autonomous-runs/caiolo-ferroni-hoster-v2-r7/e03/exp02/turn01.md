```python
from itertools import product, combinations_with_replacement
from math import comb, prod
import numpy as np
import sympy as sp

m = (1,)*6 + (4,)*3
shape = tuple(i+1 for i in m)
grid = list(product(*(range(n) for n in shape)))
first = [(1,4,4), (2,3,4), (3,3,3)]
triples = first + [v for v in combinations_with_replacement(range(1,5), 3)
                   if sum(v) >= 6 and v not in first]
t = sp.symbols("t")
eps = sp.Rational(1, 10**10)

def line_mask(s):
    return sum(1 << (int(c)-1) for c in s)

def rank_table(pappus):
    lines = {line_mask(s) for s in ("123","456","157","247","168","348","269","359")}
    if pappus:
        lines.add(line_mask("789"))
    return [min(3, S.bit_count()) - int(S in lines) for S in range(512)]

def subset_transform(values):
    # At v, sum values[u] times prod_i binom(v_i,u_i) for u <= v.
    out = values.copy()
    for i, size in enumerate(m):
        axis = np.moveaxis(out, i, 0)
        for n in range(size, 0, -1):
            for j in range(n):
                axis[n] += comb(n,j)*axis[j]
    return out

support = {v:sum((n>0) << i for i,n in enumerate(v)) for v in grid}
tables = [rank_table(False), rank_table(True)]
assert all(tables[0][S]-tables[1][S] == int(S == line_mask("789")) for S in range(512))

def compute(R):
    # v counts copies in E-F. Its dual corank k is |v|-r_N(v).
    # F is flat iff each single-copy deletion from v preserves primal rank.
    layer = np.full(shape, -1, dtype=int)
    for v in grid:
        S = support[v]
        if all(n != 1 or R[S ^ (1<<i)] == R[S] for i,n in enumerate(v)):
            layer[v] = sum(v)-R[S]
    Z, result = [], {}
    for k in range(int(layer.max())+1):
        sel = layer == k
        h = np.zeros((int(sel.sum()), k+1), dtype=object)
        h[:,k] = (-1)**k
        for j in range(k):
            d = k-j
            u = Z[j][sel] * (-1)**(d+1)
            for s in range(d+1):
                h[:,s:s+u.shape[1]] += u
        if k:
            assert np.all(h[:,k] == 0)
            h = h[:,:k]
            assert np.array_equal(h, h[:,::-1])
        values = np.zeros(shape+(h.shape[1],), dtype=object)
        values[sel] = h
        for abc in triples:
            v = (1,)*6 + abc
            if layer[v] != k:
                continue
            H = tuple(map(int,values[v]))
            # Independent normalization: spanning dual subsets are complements
            # of independent primal subsets; use the subset expansion of chi(0).
            muabs = sum((-1)**(3-R[S])*prod(v[i] for i in range(9) if S>>i&1)
                        for S in range(512) if R[S] == S.bit_count())
            assert k == 3+sum(abc) and H[0] == muabs > 0
            rem = list(H)
            gamma = []
            for i in range((k-1)//2+1):
                a = rem[i]
                gamma.append(a)
                for s in range(k-2*i):
                    rem[i+s] -= a*comb(k-1-2*i,s)
            assert not any(rem)
            result[abc] = H,tuple(gamma)
        Z.append(subset_transform(values))
    assert len(result) == len(triples)
    return result

answers = [compute(R) for R in tables]
bands = {}
failures = []
for abc in triples:
    r = 3+sum(abc)
    for mode, ans in zip(("NP","P"), answers):
        H,g = ans[abc]
        G = sp.Poly.from_list(list(reversed(g)), t, domain=sp.QQ)
        Q = G.sqf_part()
        sturm = Q.sturm()
        def variation(signs):
            a = [s for s in signs if s]
            return sum(x!=y for x,y in zip(a,a[1:]))
        left = variation([sp.sign(p.LC())*(-1)**p.degree() for p in sturm])
        right = variation([sp.sign(p.eval(0)) for p in sturm])
        if left-right != Q.degree():
            failures.append((abc,mode,H,g,Q.degree(),left,right))
            continue
        I = [ab for ab,mult in G.intervals(eps=eps)]
        bands[abc,mode] = I
        assert len(I) == Q.degree() and all(b<0 for a,b in I)
        if abc in first:
            # Outer bounds in units of 10^-8, with both endpoints exact.
            bins = [(int(sp.floor(a*10**8)),int(sp.ceiling(b*10**8))) for a,b in I]
            print(abc,mode,"gamma",g,"Sturm V(-inf),V(0)",(left,right),
                  "root intervals / 10^8",bins)
print("triples",len(triples),"polynomials",2*len(triples),"failures",failures,flush=True)

for r in sorted({3+sum(v) for v in triples}):
    keys = [(v,mode) for v in triples if 3+sum(v)==r for mode in ("NP","P")]
    if not all(key in bands for key in keys):
        continue
    n = len(bands[keys[0]])
    if not all(len(bands[key]) == n for key in keys):
        print("unequal square-free degrees",r)
        continue
    sep = []
    for i in range(n-1):
        lo = max(bands[key][i][1] for key in keys)
        hi = min(bands[key][i+1][0] for key in keys)
        if lo >= hi:
            sep.append(None)
            continue
        for q in range(1,100001):
            p = sp.floor(q*lo)+1
            if p < q*hi:
                sep.append(p/q)
                break
        else:
            sep.append((lo+hi)/2)
    if None not in sep:
        for v,mode in keys:
            g = answers[int(mode=="P")][v][1]
            assert len(g)==n+1 and g[-1]>0 and g[0]>0
            for i,z in enumerate(sep):
                assert (-1)**(n-1-i)*sum(c*z**j for j,c in enumerate(g)) > 0
    print("rank",r,"polys",len(keys),"distinct negative gamma roots",n,
          "common rational separators",sep)
```
