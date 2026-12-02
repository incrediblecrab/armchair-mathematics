```python
import numpy as np
import sympy as sp
from functools import lru_cache
from math import comb

z, y = sp.symbols("z y")  # z = b-t
lines = [(i, j, i ^ j) for i in range(1, 8) for j in range(i+1, 8)
         if j < (i ^ j)]
assert len(lines) == 7

@lru_cache(None)
def geometry(t):
    shape = (t+1,) * 7
    C = np.indices(shape, dtype=np.int16)
    total = C.sum(axis=0)
    rank = np.minimum(total, 3*t)
    for v in C:
        rank = np.minimum(rank, t + total - v)
    for i, j, k in lines:
        rank = np.minimum(rank, 2*t + total - C[i-1] - C[j-1] - C[k-1])
    flat = np.ones(shape, dtype=bool)
    for i in range(7):
        R = rank.swapaxes(0, i)
        flat.swapaxes(0, i)[:-1] &= R[1:] > R[:-1]
    inds = [np.flatnonzero(flat & (rank == h)) for h in range(3*t+1)]
    assert len(inds[0]) == len(inds[-1]) == 1
    print("t, flat types by rank:", t, list(map(len, inds)), flush=True)
    return shape, inds

@lru_cache(None)
def gamma(t, sizes):
    shape, inds = geometry(t)
    r = 3*t
    acc = [np.zeros((len(ix), (h - int(h == r))//2 + 1), dtype=object)
           for h, ix in enumerate(inds)]
    acc[0][0, 0] = 1
    for k in range(r):
        m = acc[k].shape[1]
        A = np.zeros(shape + (m,), dtype=object)
        rows = A.reshape(-1, m)
        rows[inds[k]] = acc[k]
        # Product binomial transform: sum over actual subflats, not just types.
        for axis, n in enumerate(sizes):
            V = A.swapaxes(0, axis)
            for u in range(t, 0, -1):
                for v in range(u):
                    w = comb(n if u == t else u, v)
                    if w == 1:
                        V[u] += V[v]
                    else:
                        V[u] += w * V[v]
        for h in range(k+1, r+1):
            d = h-k
            e = d - int(h == r)
            S = rows[inds[h]]
            for j in range(e//2+1):
                # Signed U_e, where U_e=(1+...+x^e)/(1+x)^e.
                w = (-1)**(d+1+j) * comb(e-j, j)
                acc[h][:, j:j+m] += w * S
    return tuple(map(int, acc[-1][0]))

def sturm(P):
    P = P.clear_denoms(convert=True)[1].primitive()[1]
    seq = [P]
    if P.degree() > 0:
        seq.append(P.diff().primitive()[1])
    while len(seq) > 1 and seq[-1].degree() > 0:
        a, b = seq[-2:]
        rem = a.prem(b)
        if rem.is_zero:
            break
        sign = -1 if b.LC() < 0 and (a.degree()-b.degree()+1) % 2 else 1
        seq.append((-sign * rem).primitive()[1])
    def variations(vals):
        s = [int(sp.sign(v)) for v in vals if v != 0]
        return sum(i != j for i, j in zip(s, s[1:]))
    return (variations([p.LC()*(-1)**p.degree() for p in seq]),
            variations([p.eval(0) for p in seq]),
            variations([p.LC() for p in seq]))

families = {}
for t in (2, 3):
    for a in (t, 2*t, 32*t):
        for name, point in (("line", 3), ("basis", 4)):
            samples = []
            for b in range(t, 2*t+1):  # last value is an out-of-sample check
                n = [t]*7
                n[0] = n[1] = a
                n[point-1] = b
                samples.append(gamma(t, tuple(n)))
            differences = []
            while len(samples) > 1:
                differences.append(samples[0])
                samples = [tuple(v-u for u, v in zip(p, q))
                           for p, q in zip(samples, samples[1:])]
            assert not any(samples[0])
            G = sp.expand(sum(sum(c*y**i for i, c in enumerate(row)) *
                              sp.prod(z-j for j in range(k))/sp.factorial(k)
                              for k, row in enumerate(differences)))
            families[t, a, name] = G
            gy = sp.Poly(G, y)
            base = sp.Poly(G.subs(z, 0), y)
            print("FAMILY", t, a, name, "Newton rows", differences, flush=True)
            print("base degree, Sturm V(-inf,0,+inf):", base.degree(), sturm(base))
            # Root counts are constant off the zeros of these three polynomials.
            for label, expr in (("leading", gy.LC()), ("constant", gy.TC()),
                                ("discriminant", sp.discriminant(G, y))):
                p = sp.Poly(expr, z)
                if p.is_zero:
                    print(label, "identically zero")
                    continue
                vm, v0, vp = sturm(p)
                print(label, "degree", p.degree(), "sign at z=0", sp.sign(p.eval(0)),
                      "V(0,+inf)", (v0, vp))
                if v0 != vp or p.eval(0) == 0:
                    print("critical isolators", p.intervals(inf=0, eps=sp.Rational(1, 8)))
            print(flush=True)
```
