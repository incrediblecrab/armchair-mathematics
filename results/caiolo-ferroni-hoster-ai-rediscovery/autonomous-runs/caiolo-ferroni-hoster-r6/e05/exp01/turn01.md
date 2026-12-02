```python
from itertools import product
from fractions import Fraction
from math import comb, gcd
from collections import Counter
import numpy as np
import sympy as sp

def primitive(p):
    p = list(p)
    while p and not p[-1]:
        p.pop()
    if p:
        d = gcd(*p)
        p = [a // d for a in p]
    return p

def sturm(p):
    a = primitive(p)
    b = primitive([i*a[i] for i in range(1, len(a))])
    seq = [a]
    while b:
        seq.append(b)
        h = a[:]
        while len(h) >= len(b):
            shift = len(h) - len(b)
            lc = h[-1] * (1 if b[-1] > 0 else -1)
            h = [x*abs(b[-1]) for x in h]
            for i, x in enumerate(b):
                h[shift+i] -= lc*x
            h = primitive(h)
        a, b = b, [-x for x in h]
    return seq

def variations(values):
    signs = [v > 0 for v in values if v]
    return sum(a != b for a,b in zip(signs, signs[1:]))

def homogeneous(p, a, b):
    v, den = p[-1], 1
    for z in reversed(p[:-1]):
        den *= b
        v = v*a + z*den
    return v

def compute_grid(c):
    r = sum(c)
    d = [c[i] + c[(i+1)%4] for i in range(4)]
    grid = [list(range(di)) + [di+n for n in (0,1,8,64,512)] for di in d]
    choices = [[ci] + g[di:] for ci, di, g in zip(c,d,grid)]
    shape = tuple(map(len,grid))
    axes = np.ix_(*(np.array(g, dtype=np.int64) for g in grid))

    # A class is saturated iff one minimizing vertex cover contains both its blocks.
    costs = []
    for U in range(16):
        internal = sum(1 << i for i in range(4)
                       if (U >> i)&1 and (U >> ((i+1)%4))&1)
        cost = sum(ci for i,ci in enumerate(c) if (U >> i)&1)
        cost += sum(axes[i] for i in range(4) if not ((internal >> i)&1))
        costs.append((internal,cost))
    rank = np.full(shape, r, dtype=np.int64)
    for _,cost in costs:
        rank = np.minimum(rank,cost)
    sat = np.zeros(shape,dtype=np.int64)
    for internal,cost in costs:
        sat |= np.where(rank == cost, internal, 0)
    levels = [rank == u for u in range(r+1)]

    # Evaluate integer polynomials at a radix larger than every coefficient.
    # There are <= n^r maximal chains, <= 2^r subchains per maximal chain,
    # and the product of the interval factors has coefficient norm <= 2^r.
    width = (sum(g[-1] for g in grid).bit_length()+2)*(r+1)+2
    B = 1 << width
    brackets = [(B**i-1)//(B-1) for i in range(r+2)]
    F = np.zeros(shape,dtype=object)
    H = np.zeros(shape,dtype=object)
    F[(0,)*4] = H[(0,)*4] = 1
    weights = [[np.array([comb(b,a) for b in g[a+1:]],dtype=object)
                .reshape(-1,1,1,1) for a in range(di)] for g,di in zip(grid,d)]

    # F=K^{-1}, H=FV. A type a is a flat in the restriction to b iff
    # saturated coordinates stay equal. Its subflat multiplicity is prod C(b_i,a_i).
    for u in range(r):
        total = np.zeros(shape,dtype=object)
        for mask in np.unique(sat[levels[u]]):
            sel = levels[u] & (sat == mask)
            z = np.zeros(shape,dtype=object)
            z[sel] = F[sel]
            for i in range(4):
                if not ((int(mask) >> i)&1):
                    v = np.moveaxis(z,i,0)
                    for a in reversed(range(d[i])):
                        v[a+1:] += weights[i][a]*v[a]
            total += z
        for e in range(1,r-u+1):
            level = levels[u+e]
            w = total[level] if e%2 else -total[level]
            F[level] += w*brackets[e+1]
            H[level] += w*brackets[e]

    result = {}
    for m in product(*choices):
        idx = tuple(g.index(mi) for g,mi in zip(grid,m))
        assert rank[idx] == r
        packed = H[idx]
        assert packed > 0 and packed >> (width*r) == 0
        h = [(packed >> (width*j)) & (B-1) for j in range(r)]
        assert h == h[::-1]
        gamma = []
        for j in range((r-1)//2+1):
            gamma.append(h[j] - sum(z*comb(r-1-2*i,j-i)
                                      for i,z in enumerate(gamma)))
        assert all(z > 0 for z in gamma)
        result[m] = tuple(gamma)
    return choices, result

def analyze(c, choices, result):
    x = sp.Symbol('x')
    k = (sum(c)-1)//2
    hist = Counter()
    gaps = {j: [] for j in range(1,k)}
    for idx,(m,g) in enumerate(result.items()):
        p = sp.Poly.from_list(list(reversed(g)),x,domain=sp.ZZ).sqf_part()
        seq = sturm([int(z) for z in reversed(p.all_coeffs())])
        vm = variations([h[-1]*(-1)**(len(h)-1) for h in seq])
        vz = variations([h[0] for h in seq])
        vp = variations([h[-1] for h in seq])
        hist[k, p.degree(), vm,vz,vp] += 1
        if vm-vz != p.degree():
            print("FAILURE", c,m,g,"Sturm",vm,vz,vp,flush=True)
        if idx == 0:
            candidates = {Fraction(-a,b) for a in range(1,33) for b in range(1,41)}
            for q in sorted(candidates,key=lambda q:(abs(q.numerator)+q.denominator,q)):
                a,b = q.as_integer_ratio()
                vals = [homogeneous(h,a,b) for h in seq]
                j = vm - variations(vals)
                if vals[0] and j in gaps:
                    gaps[j].append((a,b))
        for j,qs in gaps.items():
            gaps[j] = [(a,b) for a,b in qs
                       if (-1)**(k-j)*homogeneous(g,a,b) > 0]
    print("capacities",c,"parameters",len(result),"distinct Gamma",len(set(result.values())),
          "histogram (degree,square-free degree,V(-inf),V(0),V(+inf))",dict(hist),
          flush=True)
    print("common interior separators, left to right:",
          [qs[0] if qs else None for qs in gaps.values()],flush=True)
    for ix in ((0,0,0,0),(2,1,2,1),(5,5,0,0),(5,0,5,0),(5,1,4,3)):
        m = tuple(ch[j] for ch,j in zip(choices,ix))
        print("m",m,"ascending Gamma",result[m],flush=True)

for c in ((1,2,3,4),(1,2,4,5)):
    choices, result = compute_grid(c)
    analyze(c,choices,result)
```
