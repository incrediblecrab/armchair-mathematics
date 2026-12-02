```python
from itertools import combinations
from math import comb
import numpy as np
import sympy as sp

edges = list(combinations(range(5), 2))
L = sp.zeros(10, 10)
R = sp.zeros(6, 10)
for e, (i, j) in enumerate(edges):
    for k, v in enumerate((j-i, j*j-i*i)):
        L[2*i+k, e] = v
        L[2*j+k, e] = -v
for row, (i, j) in enumerate(combinations(range(1, 5), 2)):
    for edge, sign in [((0, i), 1), ((i, j), 1), ((0, j), -1)]:
        R[row, edges.index(edge)] = sign

# A plane trace is (dimension, slope); slope = second / first.
def side(A):
    a, b = A[:, 0], A[:, 1]
    ranks, traces = [], []
    witnesses = {}
    for mask in range(1024):
        J = [j for j in range(10) if mask >> j & 1]
        ann = A[:, J].T.nullspace()
        ranks.append(A.rows - len(ann))
        constraints = [(v.dot(a), v.dot(b)) for v in ann]
        nz = [(u, v) for u, v in constraints if u or v]
        if not nz:
            key = (2, None)
        else:
            u, v = nz[0]
            if any(u*y != v*x for x, y in nz[1:]):
                key = (0, None)
            else:
                key = (1, -u/v if v else sp.oo)
                witnesses.setdefault(key[1], [edges[j] for j in J])
        traces.append(key)
    types = list(dict.fromkeys(traces))
    return (np.array(ranks, dtype=np.int8), types,
            np.array([types.index(k) for k in traces], dtype=np.intp), witnesses)

lr, lt, li, lw = side(L)
rr, rt, ri, rw = side(R)
print("L rank, interface slopes:", lr[-1], sorted(lw), flush=True)
print("R rank, interface slopes:", rr[-1], sorted(rw), flush=True)
print("Nonaxis witnesses L:", {str(s): lw[s] for s in sorted(lw) if s not in (0, sp.oo)})
print("Nonaxis witnesses R:", {str(s): rw[s] for s in sorted(rw) if s not in (0, sp.oo)})
exceptional = sorted({v/u for u in lw for v in rw
                      if u not in (0, sp.oo) and v not in (0, sp.oo)})
generic = next(sp.Integer(i) for i in range(1, len(exceptional)+2) if i not in exceptional)
print("Exceptional lambdas:", exceptional, "generic:", generic, flush=True)

def intersection(left, right, lam):
    i, u = left
    j, v = right
    if i != 1 or j != 1:
        return min(i, j)
    if u == sp.oo or v == sp.oo:
        return int(u == v)
    return int(lam*u == v)

def glued_ranks(lam):
    tab = np.array([[intersection(u, v, lam) for u in lt] for v in rt], dtype=np.int8)
    # Right masks have bits 0,1 clear: c,d are discarded.
    return (rr[::4, None] + lr[None, :] - tab[ri[::4, None], li[None, :]]).ravel()

def dual_chow(rk):
    n, N, r = 18, len(rk), int(rk[-1])
    assert N == 1 << n and r == 11
    flat = np.ones(N, dtype=bool)
    for i in range(n):
        v = rk.reshape(-1, 2, 1 << i)
        flat.reshape(-1, 2, 1 << i)[:, 0, :] &= v[:, 0, :] < v[:, 1, :]
    idx = [np.flatnonzero(flat & (rk == j)) for j in range(r+1)]
    assert idx[0].tolist() == [0] and idx[-1].tolist() == [N-1]

    # A[F] = (B^{-1})_{0F}, B_j = (-1)^j(1+...+x^j).
    # Propagate A[G] to all strict superflats F by the inverse recurrence.
    A = [np.zeros((len(idx[j]), j+1), dtype=np.int64) for j in range(r+1)]
    A[0][0, 0] = 1
    bounds = [1] + [0]*r
    H = [0]*(r+1)
    for j in range(r+1):
        p = A[j]
        assert p.min() >= 0 and np.array_equal(p, p[:, ::-1])
        mass = sum(map(int, p.max(axis=1)))
        assert mass < 2**63
        total = p.sum(axis=0)
        # H* = B^{-1} Z, Z_d=(-x)^d, Propositions 4.6-4.7.
        for h, val in enumerate(total):
            H[r-j+h] += (-1)**(r-j) * int(val)
        if 0 < j < r-1:
            z = np.zeros((N, j+1), dtype=np.int64)
            z[idx[j]] = p
            for i in range(n):
                v = z.reshape(-1, 2, 1 << i, j+1)
                v[:, 1] += v[:, 0]
        for k in range(j+1, r+1):
            d = k-j
            bounds[k] += (d+1)*mass
            assert bounds[k] < 2**63
            q = total if k == r or j == 0 else z[idx[k]]
            for shift in range(d+1):
                dest = A[k][:, shift:shift+j+1]
                if d % 2:
                    dest += q
                else:
                    dest -= q
    assert H.pop() == 0 and H == H[::-1]
    g = []
    for i in range((r-1)//2+1):
        g.append(H[i] - sum(g[m]*comb(r-1-2*m, i-m) for m in range(i)))
    assert H == [sum(a*comb(r-1-2*m, i-m) for m, a in enumerate(g)
                        if 0 <= i-m <= r-1-2*m) for i in range(r)]
    return list(map(len, idx)), H, g

t = sp.symbols("t")
def sturm_certificate(coeff):
    p = sp.Poly.from_list(coeff[::-1], t, domain=sp.QQ)
    sf = p.sqf_part()
    seq = sf.sturm()
    def variations(vals):
        s = [sp.sign(v) for v in vals if v != 0]
        return sum(a != b for a, b in zip(s, s[1:]))
    return (sf.degree(), variations([(-1)**q.degree()*q.LC() for q in seq]),
            variations([q.eval(0) for q in seq]))

base = glued_ranks(generic)
parity = np.array([(-1)**m.bit_count() for m in range(1 << 18)], dtype=np.int8)
first = [k for k in (sp.Integer(-1), sp.Rational(-4, 3)) if k in exceptional]
params = first + [k for k in exceptional if k not in first] + [generic]
rows = {}
for lam in params:
    rk = glued_ranks(lam)
    flats, H, g = dual_chow(rk)
    assert g[0] == -int(parity[rk == 11].sum())
    assert np.all((base-rk == 0) | (base-rk == 1))
    print("lambda", lam, "changed subset ranks", np.count_nonzero(base-rk),
          "flat count", sum(flats), "gamma ascending", g,
          "Sturm (sqf degree,V(-inf),V(0)) G,H", sturm_certificate(g),
          sturm_certificate(H), flush=True)
    rows[lam] = g

# Look for a common exact sign certificate, in addition to the individual Sturm counts.
def scaled(g, c):
    a, b = int(c.p), int(c.q)
    return sum(v*a**i*b**(5-i) for i, v in enumerate(g))

cuts = sorted({sp.Rational(-a, 1) for a in range(1, 17)} |
              {sp.Rational(-1, b) for b in range(1, 1025)})
cert = []
for c in cuts:
    sign = (-1)**len(cert)
    margin = min(sign*scaled(g, c) for g in rows.values())
    if margin > 0:
        cert.append((c, margin))
        if len(cert) == 4:
            break
print("Distinct gamma rows:", len(set(map(tuple, rows.values()))),
      "common cuts and minimum signed denominator-cleared values:", cert,
      "min constant, min leading:", min(g[0] for g in rows.values()),
      min(g[-1] for g in rows.values()), flush=True)
```
