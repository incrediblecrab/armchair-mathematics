```python
from itertools import product
from math import comb, gcd
from collections import Counter
import numpy as np
import sympy as sp

def bipartite(left, right):
    return {tuple(sorted((i, j))) for i in left for j in right}

A = bipartite((1, 2, 3), (4, 5, 6))
C = bipartite((1, 4, 5), (2, 3, 7))
base = sorted(A | C)
braces = [(2, 3), (4, 5), (6, 7)]
edges = base + braces
m = len(base)
assert (len(A & C), m, len(set(edges))) == (4, 14, 17)
maskA, maskC = (sum(1 << edges.index(e) for e in K) for K in (A, C))

def rank_table(s, t):
    y = [i*i - (s if i == 6 else t if i == 7 else 0) for i in range(8)]
    cols = []
    for i, j in edges:
        v = [0]*14
        a, b = i-j, y[i]-y[j]
        g = gcd(a, b)
        a, b = a//g, b//g
        v[2*i-2:2*i] = [a, b]
        v[2*j-2:2*j] = [-a, -b]
        cols.append(v)
    upper = sp.Matrix(cols).rank()
    piv = [None]*14
    ranks = np.empty(1 << len(edges), dtype=np.uint8)

    def visit(k, mask, r):
        if r == upper:
            ranks[mask:mask+(1 << k)] = r
            return
        ranks[mask] = r
        for e in range(k):
            v = cols[e]
            for j in range(14):
                a = v[j]
                if not a:
                    continue
                q = piv[j]
                if q is None:
                    g = gcd(*v)
                    piv[j] = [u//g for u in v]
                    visit(e, mask | (1 << e), r+1)
                    piv[j] = None
                    break
                g = gcd(a, q[j])
                b, a = q[j]//g, a//g
                v = [0]*(j+1) + [b*v[h]-a*q[h] for h in range(j+1, 14)]
            else:
                visit(e, mask | (1 << e), r)
    visit(len(edges), 0, 0)
    return ranks

# Pack polynomials via evaluation at B, using arbitrary-precision integers.
# The H chain expansion from 4.6-4.7 has absolute coefficient sum at most
# n^r * 2^r * 2^r: maximal chains, choices of ranks, and kernel weights.
B = 1 << 128
geom = [(B**(d+1)-1)//(B-1) for d in range(18)]
parity = np.array([1-2*(i.bit_count() % 2) for i in range(1 << 17)],
                  dtype=np.int8)

def dual_chow(R):
    N = len(R)
    n, r = N.bit_length()-1, int(R[-1])
    assert (4*n)**r < B
    flat = np.ones(N, dtype=bool)
    for k in range(n):
        v = R.reshape(-1, 2, 1 << k)
        flat.reshape(-1, 2, 1 << k)[:, 0, :] &= v[:, 0, :] < v[:, 1, :]
    layers = [np.flatnonzero(flat & (R == i)) for i in range(r+1)]
    assert layers[0].tolist() == [0] and layers[-1].tolist() == [N-1]

    F = np.zeros(N, dtype=object)
    F[0] = 1
    H = 0
    for i, layer in enumerate(layers):
        values = F[layer]
        H += (-B)**(r-i) * sum(values)  # Proposition 4.7
        if i == r:
            break
        Z = np.zeros(N, dtype=object)
        Z[layer] = values
        for k in range(n):
            v = Z.reshape(-1, 2, 1 << k)
            v[:, 1, :] += v[:, 0, :]
        for j in range(i+1, r+1):
            d = j-i
            ids = layers[j]
            F[ids] += ((-1)**(d+1)*geom[d]) * Z[ids]  # Proposition 4.6

    h = []
    for _ in range(r):
        H, a = divmod(H, B)
        h.append(a)
    assert H == 0 and h == h[::-1]
    assert h[0] == (-1)**r * int(parity[:N][R == r].sum()) > 0
    D = r-1
    g = []
    for k in range(D//2+1):
        g.append(h[k]-sum(a*comb(D-2*i, k-i) for i, a in enumerate(g)))
    assert all(a >= 0 for a in g)
    assert all(h[k] == sum(a*comb(D-2*i, k-i) for i, a in enumerate(g)
                           if i <= k <= D-i) for k in range(D+1))
    return r, tuple(h), tuple(g)

x = sp.Symbol("x")
def variations(signs):
    signs = [s for s in signs if s]
    return sum(a != b for a, b in zip(signs, signs[1:]))

def sturm(c):
    P = sp.Poly.from_list(list(reversed(c)), x, domain=sp.QQ)
    Q = P.sqf_part()
    seq = Q.sturm()
    vm = variations([sp.sign(p.LC())*(-1)**p.degree() for p in seq])
    vz = variations([sp.sign(p.eval(0)) for p in seq])
    vp = variations([sp.sign(p.LC()) for p in seq])
    return (P.degree(), Q.degree(), vm, vz, vp), seq

results, htests, gtests, gseqs = {}, Counter(), Counter(), {}
for s, t in ((0, 0), (1, 0), (0, 1), (1, 1)):
    table = rank_table(s, t)
    kr = int(table[maskA]), int(table[maskC])
    print("placement", (s,t), "K33 ranks", kr, flush=True)
    assert kr == (8+s, 8+t)
    for b in range(8):
        rows = [u for u in range(8) if (u & b) == u]
        R = table.reshape(8, 1 << m)[rows].reshape(-1)
        r, h, g = dual_chow(R)
        hs, _ = sturm(h)
        gs, seq = sturm(g)
        htests[hs] += 1
        gtests[gs] += 1
        results[s,t,b] = (r, h, g)
        gseqs[g] = seq
        print("brace mask", b, "r", r, "G low-to-high", g, flush=True)
        if hs[2]-hs[3] != hs[1]:
            print("CANDIDATE", s, t, b, "H", h, "Sturm", hs, flush=True)

print("Sturm (degree,squarefree degree,V(-inf),V(0),V(+inf))")
print("H:", dict(htests), "G:", dict(gtests))
print("distinct G:", len(gseqs))
print("H for unbraced 00:", results[0,0,0][1])
for b in range(8):
    rows = [results[s,t,b] for s,t in ((0,0),(1,0),(0,1),(1,1))]
    if len({v[0] for v in rows}) == 1:
        print("mixed", b, tuple(a-c-d+e for a,c,d,e in zip(*(v[2] for v in rows))))
    else:
        print("rank changes", b, [v[0] for v in rows])

if len({len(g) for g in gseqs}) == 1:
    d = len(next(iter(gseqs)))-1
    cuts = {}
    for exponent in range(-20, 7):
        z = -sp.Integer(2)**exponent
        counts = set()
        for seq in gseqs.values():
            if seq[0].eval(z) == 0:
                break
            counts.add(variations([sp.sign(p.eval(z)) for p in seq])
                       - variations([sp.sign(p.eval(0)) for p in seq]))
            if len(counts) > 1:
                break
        else:
            k, = counts
            if 0 < k < d:
                cuts.setdefault(k, []).append(z)
    for k, choices in sorted(cuts.items()):
        z = choices[len(choices)//2]
        q = sp.denom(z)
        margin = min((-1)**k*q**d*sum(a*z**j for j,a in enumerate(g))
                     for g in gseqs)
        print("common cut, roots toward zero, minimum signed scaled value:", z, k, margin)
```
