```python
from itertools import combinations
from math import comb, sqrt
from fractions import Fraction
from functools import lru_cache
import numpy as np
import sympy as sp

L = (1, 2, 3, 3, 3, 3)
n, m = len(L), sum(L)
X = 1 << (14 * (m.bit_length() + 2))
masks = np.arange(1 << m, dtype=np.int32)
size = np.fromiter((i.bit_count() for i in range(1 << m)), dtype=np.int16)
full = np.zeros(len(masks), dtype=np.int16)
pos = 0
for i, ell in enumerate(L):
    c = ((1 << ell) - 1) << pos
    full += ((masks & c) == c).astype(np.int16) << i
    pos += ell
u = [(X**(e+1)-1)//(X-1) for e in range(14)]
negA = [(-1)**(e+1)*u[e] for e in range(14)]

def invert(k, forbidden):
    # Direct flat test on every labeled subset, with no block additivity assumed.
    rankN = np.array([min(k, j.bit_count()) - (j in forbidden)
                      for j in range(1 << n)], dtype=np.int16)
    rank = size - size[full] + rankN[full]
    Rmax = min(13, int(rank[-1]))
    flat = np.ones(len(rank), dtype=bool)
    for i in range(m):
        q = 1 << i
        p = rank.reshape(-1, 2*q)
        flat.reshape(-1, 2*q)[:, :q] &= p[:, :q] < p[:, q:]
    layers = [np.flatnonzero(flat & (rank == d)) for d in range(Rmax)]
    F = np.zeros(len(rank), dtype=object)
    F[0] = 1
    totals = []
    for d, layer in enumerate(layers):
        totals.append(sum(F[layer]))
        if d+1 == Rmax:
            break
        # Subset zeta transform sums F over the actual subflats of rank d.
        z = np.zeros(len(rank), dtype=object)
        z[layer] = F[layer]
        for i in range(m):
            q = 1 << i
            w = z.reshape(-1, 2*q)
            w[:, q:] += w[:, :q]
        for e in range(d+1, Rmax):
            j = layers[e]
            F[j] += z[j]*negA[e-d]
    out = {}
    for R in range(9, Rmax+1):
        packed = sum(totals[d]*(-1)**(R-d+1)*u[R-d-1] for d in range(R))
        H = []
        for j in range(R):
            packed, c = divmod(packed, X)
            H.append(c)
        assert packed == 0 and H == H[::-1]
        g = []
        for j in range((R-1)//2+1):
            g.append(H[j]-sum(g[i]*comb(R-1-2*i,j-i) for i in range(j)))
        assert all(c > 0 for c in g)
        out[R] = tuple(g)
    return out

def value(g, t):
    p, q = t.numerator, t.denominator
    return sum(c*p**i*q**(len(g)-1-i) for i,c in enumerate(g))

def separators(g):
    roots = sorted(np.roots(np.array(g[::-1], dtype=float)))
    assert all(abs(z.imag) < 1e-8 and z.real < 0 for z in roots)
    roots = [float(z.real) for z in roots[::-1]]
    return tuple(Fraction(-sqrt(a*b)).limit_denominator(4096)
                 for a,b in zip(roots, roots[1:]))

def sturm(g):
    t = sp.Symbol("t")
    P = sp.Poly.from_list(list(g[::-1]), gens=t, domain=sp.QQ)
    Q = P.sqf_part()
    return int(Q.count_roots(-sp.oo, 0)), Q.degree()

for k in (3, 4):
    blocks = list(combinations(range(n), k))
    bits = [sum(1 << i for i in B) for B in blocks]
    typ = [tuple(L[i] for i in B) for B in blocks]
    base = invert(k, set())
    corrections = {}
    for j,T in enumerate(typ):
        if T not in corrections:
            single = invert(k, {bits[j]})
            corrections[T] = {R: tuple(a-b for a,b in zip(single[R],base[R]))
                              for R in base}

    i,j = next((i,j) for i in range(len(bits)) for j in range(i+1,len(bits))
               if (bits[i] & bits[j]).bit_count() == k-2 and typ[i] != typ[j])
    direct = invert(k, {bits[i],bits[j]})
    for R in base:
        assert direct[R] == tuple(a+b+c for a,b,c in zip(
            base[R], corrections[typ[i]][R], corrections[typ[j]][R]))
    print("direct two-block check:", k, L, blocks[i], blocks[j],
          "ranks", list(base), "highest-rank G ascending", direct[max(base)], flush=True)

    # Exhaustively solve the binary packing constraints for this small n.
    compat = [sum(1 << j for j in range(i+1,len(bits))
                  if (bits[i]&bits[j]).bit_count() <= k-2)
              for i in range(len(bits))]
    types = sorted(corrections)
    packs = {}
    def visit(avail, chosen, counts):
        packs.setdefault(tuple(counts), []).append(tuple(chosen))
        while avail:
            b = avail & -avail
            avail ^= b
            i = b.bit_length()-1
            h = types.index(typ[i])
            counts[h] += 1
            visit(avail & compat[i], chosen+[i], counts)
            counts[h] -= 1
    visit((1 << len(bits))-1, [], [0]*len(types))
    print("packing count", sum(map(len,packs.values())), "type profiles",len(packs))
    for R,g0 in base.items():
        cuts = separators(g0)
        seen = set()
        misses = 0
        for counts, reps in packs.items():
            g = tuple(v + sum(c*corrections[T][R][i] for c,T in zip(counts,types))
                      for i,v in enumerate(g0))
            if g in seen:
                continue
            seen.add(g)
            assert g[0] > 0 and g[-1] > 0
            if not all((-1)**i * value(g,t) > 0 for i,t in enumerate(cuts,1)):
                misses += 1
                nr,degree = sturm(g)
                if nr < degree:
                    chosen = reps[0]
                    exact = invert(k, {bits[j] for j in chosen})[R]
                    assert exact == g
                    print("COUNTEREXAMPLE:",k,L,R,[blocks[j] for j in chosen],
                          g,"square-free Sturm:",nr,degree,flush=True)
                    raise SystemExit
        print("k,R",k,R,"distinct G",len(seen),"baseline separators",
              list(map(str,cuts)),"requiring individual Sturm",misses,flush=True)
```
