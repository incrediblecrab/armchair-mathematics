```python
from itertools import product, combinations
from math import comb, prod
import numpy as np
import sympy as sp

t = sp.symbols("t")
common = ("123", "456", "157", "247", "168", "348", "269", "359")
shape = (4, 2, 2, 2, 2, 2, 4, 4, 4)
types = list(product(*(range(s) for s in shape)))
index = {w: i for i, w in enumerate(types)}
N, R = len(types), 14
params = [(a, b, c) for a, b, c in product(range(1, 4), repeat=3)
          if 9 <= 2 + 2*a + b + c <= R]

def line_mask(line):
    return sum(1 << (int(i)-1) for i in line)

def solve(pappus):
    lines = set(map(line_mask, common + (("789",) if pappus else ())))
    assert all((s & u).bit_count() <= 1 for s, u in combinations(lines, 2))
    rank = [2 if s in lines else min(3, s.bit_count()) for s in range(512)]
    groups = [[] for _ in range(R+1)]
    for i, w in enumerate(types):
        # w counts remaining copies. A flat has no coloop in its complement.
        s = sum(1 << j for j, v in enumerate(w) if v)
        if all(v != 1 or rank[s ^ (1 << j)] == rank[s] for j, v in enumerate(w)):
            groups[sum(w)-rank[s]].append(i)
    groups = [np.array(ix, dtype=np.intp) for ix in groups]

    # A single last-column solve serves every parameter: the upper interval
    # depends on the remaining vector w, not on how many copies were selected.
    H = np.zeros((N, R+1), dtype=object)
    for n, ix in enumerate(groups):
        H[ix, n] = (-1)**n                         # V_{w,top}
    for k in range(R):
        src = groups[k]
        width = max(1, k)
        assert not H[src, width:].any()
        Z = np.zeros((N, width), dtype=object)
        Z[src] = H[src, :width]
        tensor = Z.reshape(shape + (width,))
        for axis in range(9):
            A = np.moveaxis(tensor, axis, 0)
            for i in range(len(A)-1, 0, -1):
                for j in range(i):
                    A[i] += comb(i, j) * A[j]
        # Z[w] now sums h_v over rank-k destinations, with weight
        # product_j binom(w_j,v_j). The unique top is included at k=0.
        for n in range(k+1, R+1):
            dst, d = groups[n], n-k
            term = (-1)**(d+1) * Z[dst]
            for j in range(d+1):
                H[dst, j:j+width] += term

    result = {}
    for a, b, c in params:
        w = (c, 1, 1, 1, 1, 1, a, a, b)
        r, i = sum(w)-3, index[w]
        assert i in groups[r] and not H[i, r:].any()
        h = list(map(int, H[i, :r]))
        assert h == h[::-1]
        # Independent check: spanning sets of the dual are complements
        # of independent sets of the primal, giving its signed Mobius number.
        expected = 0
        for size in range(4):
            for I in combinations(range(9), size):
                if rank[sum(1 << j for j in I)] == size:
                    expected += (-1)**(3-size) * prod(w[j] for j in I)
        assert h[0] == expected
        gamma = []
        for j in range((r-1)//2+1):
            coeff = h[j]
            gamma.append(coeff)
            for k in range(r-2*j):
                h[j+k] -= coeff * comb(r-1-2*j, k)
        assert not any(h)
        result[a,b,c] = tuple(gamma)
    return result

def sturm(g):
    P = sp.Poly.from_list(list(reversed(g)), gens=t, domain=sp.QQ)
    Q = P.sqf_part()
    chain = Q.sturm()
    def variations(vals):
        signs = [1 if v > 0 else -1 for v in vals if v != 0]
        return sum(a != b for a, b in zip(signs, signs[1:]))
    vm = variations([f.LC()*(-1)**f.degree() for f in chain])
    vz = variations([f.eval(0) for f in chain])
    vp = variations([f.LC() for f in chain])
    return P.degree(), Q.degree(), vm, vz, vp

P, NP = solve(True), solve(False)
print("gamma coefficients ascending; Sturm tuple=(degree,sqfree_degree,V(-inf),V(0),V(+inf))")
for a,b,c in sorted(params, key=lambda p: (2*p[0]+p[1]+p[2], p)):
    key = a,b,c
    assert NP[key][0] - P[key][0] == a*a*b
    r = 2+2*a+b+c
    for label, g in (("789 present", P[key]), ("789 absent", NP[key])):
        print(r, key, label, g, sturm(g), flush=True)

print("matched pairs:", len(params))
print("pairs with strict increase in every gamma coefficient on relaxation:",
      sum(all(x < y for x,y in zip(P[p], NP[p])) for p in params))
for r in range(9, R+1):
    gs = [D[p] for p in params if 2+2*p[0]+p[1]+p[2] == r for D in (P,NP)]
    d = (r-1)//2
    # Seek the same exact separating points for both partners and all
    # multiplicities at this rank. Failure here does not affect the Sturm test.
    cuts = []
    for e in range(16, -41, -1):
        num, den = -(1 << max(0,e)), 1 << max(0,-e)
        wanted = (-1)**(d-1-len(cuts))
        if all(wanted * sum(v*num**j*den**(d-j) for j,v in enumerate(g)) > 0
               for g in gs):
            cuts.append(str(sp.Rational(num,den)))
            if len(cuts) == d-1:
                break
    print("rank", r, "pairs", len(gs)//2, "common interior separators:",
          cuts if len(cuts) == d-1 else "not found")
```
