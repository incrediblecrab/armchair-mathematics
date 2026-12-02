```python
from itertools import product, combinations
from math import comb
import numpy as np
import sympy as sp

R = 13
x = sp.Symbol("x")
states = list(product(range(2), repeat=2))

def sturm(P):
    Q = P.sqf_part().to_field()
    seq = Q.sturm()
    def variations(values):
        signs = [1 if v > 0 else -1 for v in values if v != 0]
        return sum(a != b for a, b in zip(signs, signs[1:]))
    return Q.degree(), tuple(variations(vals) for vals in (
        [p.LC() * (-1)**p.degree() for p in seq],
        [p.TC() for p in seq],
        [p.LC() for p in seq]))

def zeta(A):
    # For each b, sum A[a] * product_i binom(b_i,a_i) over a <= b.
    for i in range(5):
        V = np.moveaxis(A, i, 0)
        for k in range(1, len(V)):
            V[k:] = V[k:] + V[k-1:-1]
    return A

def lattice(n, s, t):
    slots = [16 | (1 << i) for i in range(4)] + [16]*4
    for triple, switch in [((1,2,4), s), ((2,4,8), t)]:
        if switch:
            slots.extend([sum(triple), *triple])
        else:
            slots.extend(a | b for a,b in combinations(triple, 2))
    shape = tuple(v+1 for v in n)
    coords = np.indices(shape, dtype=np.int16)
    rank = np.full(shape, R, dtype=np.int16)
    for J in range(32):
        p = sum(bool(slot & J) for slot in slots)
        bound = p + sum((coords[i] for i in range(5) if not (J >> i & 1)), 0)
        np.minimum(rank, bound, out=rank)
    flat = np.ones(shape, dtype=bool)
    for i in range(5):
        F, D = np.moveaxis(flat, i, 0), np.moveaxis(rank, i, 0)
        F[:-1] &= D[1:] > D[:-1]
    assert rank[n] == R and flat[n] and flat.sum() == (flat & (rank < R)).sum()+1
    assert rank[n[:4]+(0,)] == 10+s+t and flat[n[:4]+(0,)]
    byrank = [np.nonzero(flat & (rank == j)) for j in range(R+1)]
    # Independent constant check: the full-rank subset sum is mu(bottom,top).
    weight = np.ones(shape, dtype=np.int64)
    for i, ni in enumerate(n):
        weight *= np.array([(-1)**v * comb(ni,v) for v in range(ni+1)])[coords[i]]
    constant = (-1)**R * int(weight[rank == R].sum())
    small = tuple(int(rank[tuple(ni if J >> i & 1 else 0 for i,ni in enumerate(n))])
                  for J in range(32) if J.bit_count() in (1,2))
    return shape, byrank, constant, small

def compute(shape, byrank, direct=False):
    # The flag calculation sums Theorem 4.9 over chains. For an internal
    # rank gap d, the stable-set weight is U_d; for the last it is U_(d-1).
    # In direct mode, independently solve h*bar(kappa)=-delta at 13 points.
    X = np.array(list(range(2,15)), dtype=object)
    width = len(X) if direct else 1
    base = np.zeros(shape+(width,), dtype=object)
    base[(0,)*5] = 1
    Z = [zeta(base)]
    for j in range(1, R+1):
        I = byrank[j]
        rows = len(I[0])
        if direct:
            S = np.zeros((rows,width), dtype=object)
            T = np.zeros_like(S)
            for k, Zk in enumerate(Z):
                d = j-k
                prior = Zk[I]
                S += prior * ((-X)**d)
                T += prior * (-1)**d
            # Write h=p*Z_{-x}, Z_u(a,b)=u^d. Then h*kappa=p*Z_{-1}.
            # Off bottom, h*kappa=x*h, so (x-1)h=T-S and p=h-S.
            assert np.all((T-S) % (X-1) == 0)
            h = (T-S) // (X-1)
            if j == R:
                return list(map(int,h[0]))
            cur = h-S
        else:
            cur = np.zeros((rows, 1+(j-int(j==R))//2), dtype=object)
            for k, Zk in enumerate(Z):
                d = j-k
                m = d-int(j==R)
                prior = Zk[I]
                for ell in range(m//2+1):
                    c = (-1)**(d+1+ell) * comb(m-ell,ell)
                    cur[:,ell:ell+prior.shape[1]] += c * prior
            if j == R:
                return list(map(int,cur[0]))
        A = np.zeros(shape+(cur.shape[1],), dtype=object)
        A[I] = cur
        Z.append(zeta(A))

allG = []
for n in [(3,5,5,3,8), (3,7,5,3,12)]:
    data = {st: lattice(n,*st) for st in states}
    assert len({v[3] for v in data.values()}) == 1
    gammas = {st: compute(*data[st][:2]) for st in states}
    mixed = [d-b-c+a for a,b,c,d in zip(*(gammas[st] for st in states))]
    print("n =", n, "mixed G ascending =", mixed, flush=True)
    for st in states:
        shape, byrank, constant, _ = data[st]
        g = gammas[st]
        assert g[0] == constant
        G = sp.Poly.from_list(g[::-1], gens=x, domain=sp.ZZ)
        allG.append(G)
        H = sp.Poly(sum(c*x**i*(1+x)**(12-2*i) for i,c in enumerate(g)), x)
        # Thirteen exact values determine the directly inverted polynomial
        # of degree at most twelve, including in the event of a Sturm deficit.
        values = compute(shape, byrank, direct=True)
        assert values == [H.eval(a) for a in range(2,15)]
        print("state", st, "flat types", sum(len(I[0]) for I in byrank),
              "G ascending", g, "G Sturm (sfdeg,V(-inf,0,+inf))", sturm(G),
              "direct H Sturm", sturm(H), flush=True)

probes = sorted({-sp.Integer(2)**k for k in range(-30,11)}, reverse=True)
separators = []
wanted = -1
for q in probes:
    if all(sp.sign(P.eval(q)) == wanted for P in allG):
        separators.append(q)
        wanted = -wanted
        if len(separators) == 5:
            break
print("Common alternating dyadic probes from 0 toward -infinity:", separators)
```
