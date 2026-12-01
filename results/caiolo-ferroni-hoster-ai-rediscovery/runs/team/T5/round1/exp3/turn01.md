```python
import numpy as np
import sympy as sp
from collections import defaultdict
from functools import reduce
from operator import xor

x = sp.Symbol("x")
pairs = (3, 12, 48, 192)
nonbases = {pairs[i] | pairs[j] for i, j in ((0,1),(0,2),(0,3),(1,2),(1,3))}
V = [min(4, m.bit_count()) - int(m in nonbases) for m in range(256)]
F = [min(3, m.bit_count()) - int(m.bit_count() == 3 and
     reduce(xor, (i+1 for i in range(7) if m >> i & 1), 0) == 0) for m in range(128)]
Fd = [m.bit_count() - 3 + F[127 ^ m] for m in range(128)]

def marked(R, i):
    return np.array([R[m ^ ((1 << i) ^ 1)] if (m ^ (m >> i)) & 1 else R[m]
                     for m in range(len(R))], dtype=np.int16)

def connection(A, B):
    # The common point is bit 0; all other bits of the factors are disjoint.
    n = len(A).bit_length() - 1
    m = np.arange(len(A) * len(B) // 2)
    a, b = m % len(A), ((m >> n) << 1) | (m & 1)
    return A[a] + B[b] - ((A[a] == A[a | 1]) & (B[b] == B[b | 1]))

def chow(R):
    N = len(R)
    n, r = N.bit_length()-1, int(R[-1])
    flat = np.ones(N, dtype=bool)
    for i in range(n):
        view = R.reshape(-1, 2, 1 << i)
        flat.reshape(-1, 2, 1 << i)[:, 0] &= view[:, 0] < view[:, 1]
    ids = [np.flatnonzero(flat & (R == k)) for k in range(r+1)]
    assert ids[0].tolist() == [0] and ids[r].tolist() == [N-1]

    # A[k] holds coefficients of F*_{0,w} for rank-k flats w.
    # Object arrays keep all polynomial and subset sums in Python integers.
    A = [np.zeros((len(I), k+1), dtype=object) for k, I in enumerate(ids)]
    A[0][0, 0] = 1
    H = np.zeros(r+1, dtype=object)
    for k, I in enumerate(ids):
        assert np.array_equal(A[k], A[k][:, ::-1])
        total = A[k].sum(axis=0)
        H[r-k:] += (-1)**(r-k) * total                    # Prop. 4.7
        if k+1 < r:
            z = np.zeros((N, k+1), dtype=object)
            z[I] = A[k]
            for i in range(n):
                v = z.reshape(-1, 2, 1 << i, k+1)
                v[:, 1] += v[:, 0]
        for t in range(k+1, r+1):
            lower = total if t == r else z[ids[t]]
            term = lower if (t-k) % 2 else -lower
            for j in range(t-k+1):                       # Prop. 4.6
                A[t][:, j:j+k+1] += term
    h = list(map(int, H[:-1]))
    assert H[-1] == 0 and h == h[::-1] and min(h) > 0
    # Independent constant-term check by the Whitney subset expansion.
    assert h[0] == sum((-1)**(r+int(m).bit_count()) for m in np.flatnonzero(R == r))
    return sp.Poly.from_list(h[::-1], x, domain=sp.ZZ)

def variations(signs):
    s = [a > 0 for a in map(int, signs) if a]
    return sum(a != b for a, b in zip(s, s[1:]))

def sturm(H):
    Q = H.exquo(H.gcd(H.diff())).to_field()
    seq = Q.sturm()
    # Do not cast rational coefficients to integers before taking their signs.
    u = variations(sp.sign(p.LC()) * (-1)**p.degree() for p in seq)
    v = variations(sp.sign(p.nth(0)) for p in seq)
    return Q.degree(), u, v

def isolate(H):
    return [interval for interval, mult in H.intervals(eps=sp.Rational(1, 10**6))
            for _ in range(mult)]

def common_witness(lists):
    d = len(lists[0])
    assert all(len(L) == d for L in lists)
    witness = []
    for i in range(d-1):
        lo = max(L[i][1] for L in lists)
        hi = min(L[i+1][0] for L in lists)
        if lo > hi:
            return None
        for q in range(1, 101):
            z = sp.floor(q * hi) / q
            if z >= lo:
                break
        else:
            z = (lo + hi) / 2
        witness.append(z)
    return witness

Vs = {"V3": marked(V, 0), "V2": marked(V, 4)}
others = {"F7": marked(F, 0), "F7dual": marked(Fd, 0), **Vs}
others.update({f"U{s},8": marked([min(s, m.bit_count()) for m in range(256)], 0)
               for s in range(3, 7)})
groups = defaultdict(list)
groups_with_P = defaultdict(list)
print("V3/V2: marked point in three/two circuit-hyperplanes. Coefficients through the middle, ascending.")
print("Each Sturm triple is (deg Q, V(-inf), V(0)).", flush=True)
for a, A in Vs.items():
    for b, B in others.items():
        if (a, b) == ("V2", "V3"):
            continue
        R = connection(A, B)
        P, D, C = (chow(S) for S in (R, R[::2], R[1::2]-1))
        T = C * sp.Poly(x+1, x)
        assert P.nth(0) == D.nth(0) + C.nth(0)
        assert P.degree() == D.degree() == T.degree()
        def half(H):
            return [int(H.nth(i)) for i in range(H.degree()//2+1)]
        stats = [sturm(H) for H in (P, D, T)]
        print(a, b, "P", half(P), "D", half(D), "T", half(T), "Sturm(P,D,T)", stats, flush=True)
        if any(u-v != d for d,u,v in stats):
            print("ROOT DEFICIT", [(name, H.as_expr()) for name,H,(d,u,v) in
                  zip(("P","D","T"), (P,D,T), stats) if u-v != d], flush=True)
            continue
        LP, LD, LT = map(isolate, (P,D,T))
        witness = common_witness([LD, LT])
        if witness is None:
            joint = sp.polys.polytools.intervals([D.as_expr(), T.as_expr()], eps=sp.Rational(1,10**8))
            rows = [[j for j, (_, mult) in enumerate(joint) for _ in range(mult.get(i,0))]
                    for i in (0,1)]
            for i in range(D.degree()-1):
                j = max(L[i] for L in rows)
                k = min(L[i+1] for L in rows)
                if j > k:
                    print("DISJOINT GAPS", a,b,i+1,rows,joint, flush=True)
                    break
            else:
                print("Common interlacer certified by joint isolation", flush=True)
        groups[D.degree()].extend([LD, LT])
        groups_with_P[D.degree()].extend([LP, LD, LT])
for d in sorted(groups):
    print("degree", d, "common rational interlacer roots, all D,T:", common_witness(groups[d]),
          "all P,D,T:", common_witness(groups_with_P[d]), flush=True)
```
