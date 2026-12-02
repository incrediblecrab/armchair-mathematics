```python
from itertools import product
from math import comb, prod
from fractions import Fraction
from time import monotonic
import numpy as np
import sympy as sp

V = tuple(0 if s == 0 else 2 if s.bit_count() == 1 else
          3 if s.bit_count() == 2 and s != 12 else 4 for s in range(16))

def valid(p):
    return (p[0] == 0 and
            all(p[a] <= p[a | b] and p[a] + p[b] >= p[a | b] + p[a & b]
                for a in range(16) for b in range(16)))

def neighbors(p):
    for i in range(1, 16):
        for delta in (-1, 1):
            q = p[:i] + (p[i] + delta,) + p[i+1:]
            if valid(q):
                yield (i, delta), q

def flats(p):
    d = tuple(p[1 << i] for i in range(4))
    assert min(d) >= 1 and valid(p)
    coords = np.indices(tuple(a+1 for a in d))
    rank = np.full(coords.shape[1:], p[15], dtype=int)
    for s in range(16):
        rank = np.minimum(rank, p[s] + sum(coords[i] for i in range(4)
                                           if not (s >> i) & 1))
    flat = np.ones(rank.shape, dtype=bool)
    for i in range(4):
        b = flat.swapaxes(0, i)
        a = rank.swapaxes(0, i)
        b[:-1] &= a[:-1] < a[1:]
    return d, np.where(flat, rank, -1)

# In each coordinate, states 0,...,d-1 denote ordinary occupancies.
# States d+s denote the coefficient of binom(n-d,s) at FULL occupancy.
# A flat has either ordinary or FULL occupancy: d elements span the class.
def below_transform(a, d):
    for i, t in enumerate(d):
        u = a.swapaxes(0, i)
        v = u.copy()
        for b in range(t):
            for j in range(b):
                v[b] += comb(b, j) * u[j]
            for j in range(b, t):
                v[t+b] += comb(t, j-b) * u[j]
        a = v.swapaxes(0, i)
    return a

def weights(p):
    d, types = flats(p)
    r = p[15]
    D = (r-1)//2
    lift = [np.minimum(np.arange(2*t), t) for t in d]
    ranks = types[np.ix_(*lift)]
    rows = [np.flatnonzero(ranks.ravel() == h) for h in range(r+1)]
    shape = ranks.shape
    acc = np.zeros((ranks.size, D+1), dtype=object)
    acc[rows[0], 0] = 1
    out = np.zeros((len(rows[r]), D+1), dtype=object)
    assert len(rows[0]) == 1 and len(rows[r]) == prod(d)

    # L_j=(1+...+x^j)/(1+x)^j in z=x/(1+x)^2.
    L = [[1], [1]]
    for j in range(2, r+1):
        a = L[-1] + [0]*(j//2+1-len(L[-1]))
        for k, c in enumerate(L[-2]):
            a[k+1] -= c
        L.append(a)

    # Prop. 4.6: F*D=I. Prop. 4.7: H*=F*A.
    # After eliminating F*(top), the last step uses L_{gap-1}, not L_gap.
    for h in range(r):
        width = h//2+1
        a = np.zeros((ranks.size, width), dtype=object)
        a[rows[h]] = acc[rows[h], :width]
        zeta = below_transform(a.reshape(shape+(width,)), d).reshape(-1, width)
        for k in range(h+1, r+1):
            gap = k-h
            b = zeta[rows[k]]
            target = out if k == r else acc[rows[k]].copy()
            sign = 1 if gap % 2 else -1
            for j, c in enumerate(L[gap - (k == r)]):
                target[:, j:j+width] += (sign*c)*b
            if k != r:
                acc[rows[k]] = target
    return out.reshape(d+(D+1,))

def specialize(W, extras):
    a = W
    for m in extras:
        a = sum(comb(m, j)*a[j] for j in range(min(m+1, len(a))))
    return tuple(map(int, a))

def expand_gamma(g, r):
    R = r-1
    return tuple(sum(c*comb(R-2*j, i-j) for j, c in enumerate(g)
                     if j <= i <= R-j) for i in range(r))

# Independent literal Mobius -> reversed signed characteristic kernel -> H*.
def defining(p, n):
    d, ranks = flats(p)
    types = sorted((tuple(map(int, w)) for w in zip(*np.where(ranks >= 0))),
                   key=lambda w: (ranks[w], w))
    v = [tuple(n[i] if w[i] == d[i] else w[i] for i in range(4))
         for w in types]
    h = [int(ranks[w]) for w in types]
    below = [[j for j in range(k) if all(a <= b for a,b in zip(v[j], v[k]))]
             for k in range(len(v))]
    H = [[0]*max(1, k) for k in h]
    H[0][0] = 1
    for i, lo in enumerate(v):
        mu = {i: 1}
        for k in range(i+1, len(v)):
            hi = v[k]
            if any(a > b for a,b in zip(lo, hi)):
                continue
            gap = h[k]-h[i]
            c = [0]*gap
            for j in below[k]:
                if j in mu:
                    mult = prod(comb(b-a, w-a) for a,b,w in zip(lo,hi,v[j]))
                    c[h[j]-h[i]] += mult*mu[j]
            mu[k] = -sum(c)
            sign = 1 if gap % 2 else -1
            copies = prod(comb(b,a) for a,b in zip(lo,hi))
            prefix = 0
            for t, val in enumerate(c):
                prefix += val
                for s, coef in enumerate(H[i]):
                    H[k][s+t] += copies*sign*prefix*coef
    return tuple(H[-1])

def sturm(H):
    x = sp.Symbol("x")
    f = sp.Poly.from_list(list(reversed(H)), x, domain=sp.QQ).sqf_part()
    seq = f.sturm()
    def variations(vals):
        s = [int(sp.sign(a)) for a in vals if a]
        return sum(a != b for a,b in zip(s,s[1:]))
    return (f.degree(), variations(q.LC()*(-1)**q.degree() for q in seq),
            variations(q.eval(0) for q in seq), variations(q.LC() for q in seq),
            f.eval(0) == 0)

def atminus(a, t):
    n, d = -t.numerator, t.denominator
    y, power = a[-1], 1
    for c in reversed(a[:-1]):
        power *= d
        y = n*y + power*c
    return y

def separators(W):
    a = [tuple(map(int, v)) for v in W.reshape(-1, W.shape[-1]) if any(v)]
    base = a[0]
    D = len(base)-1
    if min(base[0], base[-1]) <= 0 or any(min(v[0],v[-1]) < 0 for v in a):
        return None
    roots = np.roots(list(reversed(base)))
    if any(abs(q.imag) > 1e-8 or q.real >= 0 for q in roots):
        return None
    t = sorted(-q.real for q in roots)
    sep = []
    for k, (l,u) in enumerate(zip(t,t[1:]), 1):
        candidates = set()
        for a1 in np.geomspace(l, u, 129)[1:-1]:
            for den in (4,16,64,256,4096):
                f = Fraction(float(a1)).limit_denominator(den)
                if l < float(f) < u:
                    candidates.add(f)
        sign = (-1)**k
        for f in sorted(candidates, key=lambda x:(x.numerator+x.denominator,x)):
            if sign*atminus(base,f) > 0 and all(sign*atminus(v,f) >= 0 for v in a):
                sep.append(f)
                break
        else:
            return None
    assert len(sep) == D-1 and all(a < b for a,b in zip(sep,sep[1:]))
    return tuple(map(str, sep))

start = monotonic()
cases = [((k,0,0), tuple(k*t for t in V)) for k in (1,2,3)]
cases += [((2,i,e), p) for (i,e),p in neighbors(cases[1][1])]
print("Mask order 0..15; exceptional independent pair mask 12; V =", V, flush=True)
print("Doubled-Vamos valid labeled unit neighbors:", len(cases)-3, flush=True)
for label,p in cases:
    W = weights(p)
    d = W.shape[:-1]
    sep = separators(W)
    nz = sum(any(row) for row in W.reshape(-1,W.shape[-1]))
    print(label, "rank", p[15], "nonzero weights", nz, "/", prod(d),
          "common separators at z=-t:", sep, flush=True)
    if label in ((1,0,0),(2,0,0)):
        extra = (0,0,0,0) if label[0] == 1 else (0,2,5,9)
        n = tuple(a+b for a,b in zip(d,extra))
        g = specialize(W,extra)
        H = defining(p,n)
        assert H == expand_gamma(g,p[15])
        print("DEFINITION CHECK", n, "gamma", g, "H ascending", H,
              "sqf degree,V(-inf),V(0),V(+inf),zero?", sturm(H), flush=True)
    if sep is None:
        for extra in product((0,1,7,100), repeat=4):
            g = specialize(W,extra)
            rr = np.roots(g[::-1])
            if any(abs(q.imag)>1e-7 or q.real >= 0 for q in rr):
                n = tuple(a+b for a,b in zip(d,extra))
                H = defining(p,n)
                assert H == expand_gamma(g,p[15])
                print("STURM RECHECK", p,n,H,sturm(H), flush=True)
    if monotonic()-start > 235:
        print("Time guard: stopped after",label,flush=True)
        break
```
