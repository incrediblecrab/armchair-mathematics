```python
from itertools import product
from math import comb
from fractions import Fraction
import numpy as np

def flat_types(r):
    p = []
    for s in range(16):
        k = s.bit_count()
        v = (0, 2, 3 + int(s == 12), 4, 4)[k]
        p.append({6: v + (s & 3).bit_count(), 7: v + min(3, k), 8: 2*v}[r])
    assert p[15] == r
    for s, t in product(range(16), repeat=2):
        assert p[s] <= p[s | t] and p[s] + p[t] >= p[s | t] + p[s & t]
    cap = tuple(p[1 << i] for i in range(4))

    # Capping a coordinate at its singleton rank preserves R: inserting
    # that block into a minimizing set costs at most its singleton rank.
    def rank(a):
        return min(p[s] + sum(a[i] for i in range(4) if not s >> i & 1)
                   for s in range(16))

    flats = []
    for a in product(*(range(c + 1) for c in cap)):
        k = rank(a)
        if all(a[i] == cap[i] or rank(a[:i] + (a[i]+1,) + a[i+1:]) > k
               for i in range(4)):
            flats.append((k, a))
    return cap, sorted(flats)

def gamma_table(r, cap, flats, sizes):
    q = len(sizes)
    # A flag injects into a saturated refinement, determined by at most
    # r-1 point labels. The extra factor bounds all flag h/gamma sums.
    assert 4**(r-1) * max(map(sum, sizes))**(r-1) < 2**63
    weights = {}
    for i, c in enumerate(cap):
        for a in range(c+1):
            for b in range(a+1):
                weights[i,a,b] = (comb(a,b) if a < c or b == c else
                    np.array([comb(n[i],b) for n in sizes], dtype=np.int64))
    rows = []
    for k, a in flats:
        if k == 0:
            rows.append(None)
            continue
        f = np.zeros((1 << (k-1), q), dtype=np.int64)
        f[0] = 1
        for j, (l, b) in enumerate(flats):
            if l >= k:
                break
            if l == 0 or any(y > x for x,y in zip(a,b)):
                continue
            w = 1
            for i in range(4):
                w = w * weights[i,a[i],b[i]]
            h = 1 << (l-1)
            f[h:2*h] += rows[j] * w
        rows.append(f)
    beta = rows[-1].copy()
    for i in range(r-1):
        v = beta.reshape(-1, 2, 1 << i, q)
        v[:,1] -= v[:,0]
    assert beta.min() >= 0
    g = np.zeros((q, (r-1)//2 + 1), dtype=np.int64)
    for s in range(1 << (r-2)):
        if not (s & (s << 1)):
            g[:,s.bit_count()] += beta[((1 << (r-1))-1) ^ s]
    return g.astype(object)

def differences(table, axes):
    out = table.copy()
    for i in range(axes):
        v = np.moveaxis(out, i, 0)
        t = v.copy()
        for j in range(len(v)):
            v[j] = t[0]
            t = t[1:] - t[:-1]
    return out

def evaluate_grid(coeff, coordinates):
    out = coeff
    for i, xs in enumerate(coordinates):
        B = np.array([[comb(x,k) for k in range(out.shape[i])] for x in xs],
                     dtype=object)
        out = np.moveaxis(np.tensordot(B, out, axes=(1,i)), 0, i)
    return out

def discriminant(g):
    a,b,c = (g[...,i] for i in range(3))
    if g.shape[-1] == 3:
        return b*b - 4*a*c
    d = g[...,3]
    return b*b*c*c - 4*a*c**3 - 4*b**3*d - 27*a*a*d*d + 18*a*b*c*d

def experiment(r, paired=False):
    cap, flats = flat_types(r)
    deg = (6,6) if paired else tuple(c-1 for c in cap)
    lift = (lambda u: (u[0],u[0],u[1],u[1])) if paired else tuple
    shape = tuple(d+1 for d in deg)
    sizes = [tuple(c+x for c,x in zip(cap,lift(u)))
             for u in product(*(range(k) for k in shape))]
    g = gamma_table(r,cap,flats,sizes).reshape(shape + (-1,))
    coeff = differences(g,len(deg))
    zero = (0,)*len(deg)
    print("rank",r,"paired" if paired else "unrestricted",
          "flat types",len(flats),"base tuple",cap,"base G",g[zero].tolist(),
          "min Newton coefficients of G by z-degree",
          coeff.reshape(-1,g.shape[-1]).min(axis=0).tolist(), flush=True)

    # Every flag leaves a full block at most once going downward. Thus its
    # only size-dependent factor for block i is binom(n_i,b), b < cap[i].
    # Interpolate G first, then obtain the discriminant's Newton expansion.
    h = 2 if g.shape[-1] == 3 else 4
    xs = [range(h*d+1) for d in deg]
    values = discriminant(evaluate_grid(coeff,xs))
    dc = differences(values,len(deg))
    print("discriminant Newton certificate: shape",dc.shape,"constant",dc[zero],
          "min",dc.min(),"negative",int((dc<0).sum()),
          "zero",int((dc==0).sum()),"positive",int((dc>0).sum()), flush=True)
    if values.min() < 0:
        u = tuple(map(int,np.unravel_index(values.argmin(),values.shape)))
        n = tuple(c+x for c,x in zip(cap,lift(u)))
        direct = gamma_table(r,cap,flats,[n])
        assert discriminant(direct)[0] == values[u]
        print("COUNTEREXAMPLE",n,direct[0].tolist(),values[u],flush=True)

    # Seek short, size-independent root-separating signs as a second certificate.
    C = coeff.reshape(-1,g.shape[-1])
    ts = sorted({Fraction(a,b) for a in range(1,33) for b in range(1,33)},
                key=lambda t:(t.numerator+t.denominator,t))
    signs = {-1:[],1:[]}
    for t in ts:
        a,b = t.as_integer_ratio()
        m = g.shape[-1]-1
        y = C @ np.array([(-a)**j*b**(m-j) for j in range(m+1)],dtype=object)
        for s in signs:
            if s*y[0] > 0 and (s*y).min() >= 0:
                signs[s].append((t,int(s*y[0]),int((s*y).min())))
    witnesses = [(t,) for t in signs[-1]] if m == 2 else (
        (t,u) for t in signs[-1] for u in signs[1] if t[0] < u[0])
    print("alternating sign witnesses (t, signed scaled base, min signed Newton"
          " coefficient) at z=-t:", next(iter(witnesses),None),flush=True)

for rank, paired in [(6,False),(7,False),(8,True),(8,False)]:
    experiment(rank,paired)
```
