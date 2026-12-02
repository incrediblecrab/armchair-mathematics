```python
from itertools import product, groupby
from math import comb
from fractions import Fraction
from functools import reduce
import numpy as np

def discriminant(g):
    g = list(map(int, g))
    while g and g[-1] == 0:
        g.pop()
    if len(g) < 3:
        return 1
    if len(g) == 3:
        a, b, c = g
        return b*b - 4*a*c
    a, b, c, d = g
    return b*b*c*c - 4*a*c**3 - 4*b**3*d - 27*a*a*d*d + 18*a*b*c*d

def experiment(r):
    s, h = r-3, (r-1)//2
    dim, width = (2, 5) if r == 6 else (4, 4)
    def sizes(z):
        return (z[0], z[0], z[1], z[1]) if r == 6 else tuple(z)

    p = [0 if not J else s if J.bit_count() == 1 else
         r-1 if J.bit_count() == 2 and J != 12 else r for J in range(16)]
    assert all(p[A]+p[B] >= p[A|B]+p[A&B] for A,B in product(range(16), repeat=2))
    assert all(p[A] <= p[A|B] for A,B in product(range(16), repeat=2))

    # Counts may be capped at s: including block i in J costs at most p({i})=s.
    types = list(product(range(s+1), repeat=4))
    rk = {c:min(p[J]+sum(c[i] for i in range(4) if not (J>>i)&1)
                for J in range(16)) for c in types}
    levels = [[] for _ in range(r+1)]
    for c in types:
        if all(c[i] == s or rk[c[:i]+(c[i]+1,)+c[i+1:]] > rk[c] for i in range(4)):
            levels[rk[c]].append(c)
    assert levels[0] == [(0,)*4] and levels[r] == [(s,)*4]
    flat = np.array(sum(levels, []), dtype=int)
    ranks = [j for j,lv in enumerate(levels) for _ in lv]
    offsets = np.cumsum([0]+list(map(len, levels)))
    sl = [slice(offsets[k], offsets[k+1]) for k in range(r+1)]
    cache = {}
    def matrix(N):
        factors = []
        for i,n in enumerate(N):
            if (i,n) not in cache:
                T = np.array([[0 if b < a else 1 if b == s else comb(n-a,b-a)
                               for b in range(s+1)] for a in range(s+1)], dtype=object)
                cache[i,n] = T[flat[:,i,None],flat[None,:,i]]
            factors.append(cache[i,n])
        return reduce(np.multiply, factors)

    def gamma(N):
        W = matrix(N)
        # flag[j][:,T] counts chains ending at each rank-j type, summed
        # over actual endpoints, with internal ranks T below that endpoint.
        flag = [np.array([[1]], dtype=object)]
        for j in range(1,r+1):
            parts = [W[sl[k],sl[j]].T @ flag[k] for k in range(j)]
            flag.append(np.concatenate(parts,axis=1))
        beta = flag[r][0].copy()
        for i in range(r-1):
            for T in range(len(beta)):
                if T & (1<<i):
                    beta[T] -= beta[T^(1<<i)]
        assert min(beta) >= 0
        g = [0]*(h+1)
        full = (1<<(r-1))-1
        for S in range(1<<(r-2)):
            if not (S & (S<<1)):
                g[S.bit_count()] += beta[full^S]
        return tuple(map(int,g))

    def kernel_check(N,g):
        # Z_t[A,B]=W[A,B]*t^(rank B-rank A). From the definitions,
        # kappa*=Z_{-x}^{-1} Z_{-1}; hence
        # ((x Z_{-x}-Z_{-1})/(x-1)) H* = Z_{-x}.
        # Solve the top column directly, also at x=1 by polynomial evaluation.
        W = matrix(N)
        for x in range(r):
            u = [(-1)**d * sum(x**j for j in range(d+1)) for d in range(r+1)]
            col = [0]*len(flat)
            for i in reversed(range(len(flat))):
                col[i] = (-x)**(r-ranks[i]) - sum(
                    W[i,j]*u[ranks[j]-ranks[i]]*col[j]
                    for j in range(i+1,len(flat)) if W[i,j])
            assert col[0] == sum(a*x**k*(1+x)**(r-1-2*k) for k,a in enumerate(g))

    values = np.empty((width,)*dim+(h+1,), dtype=object)
    for idx in product(range(width), repeat=dim):
        values[idx] = gamma(sizes(tuple(s+i for i in idx)))
    C = values.copy()
    for axis in range(dim):
        v = np.moveaxis(C,axis,0)
        dif = v.copy()
        for i in range(width):
            v[i] = dif[0]
            dif = dif[1:]-dif[:-1]

    def evaluate(z):
        v = C
        for n in z:
            v = np.array([comb(n-s,i) for i in range(width)], dtype=object) @ v.reshape(width,-1)
            v = v.reshape((width,)*(v.size.bit_length()*0) + (v.size,)) if False else v
        return tuple(map(int,v))

    off = (11,16) if dim == 2 else (10,15,12,17)
    offg = gamma(sizes(off))
    assert evaluate(off) == offg
    kernel_check(sizes(off),offg)
    baseg = tuple(map(int,values[(0,)*dim]))
    kernel_check((s,)*4,baseg)
    print("rank",r,"flat type counts",list(map(len,levels)),flush=True)
    for N,g in [((s,)*4,baseg),(sizes(off),offg)]:
        print("sample sizes, G ascending, discriminant:",N,g,discriminant(g))

    shifts = (0,1,2,3,4,8,16,64,256,1024)
    B = np.array([[comb(a,i) for i in range(width)] for a in shifts],dtype=object)
    tested = C
    for axis in range(dim):
        tested = np.moveaxis(np.tensordot(B,np.moveaxis(tested,axis,0),axes=(1,0)),0,axis)
    smallest = None
    negative = zero = 0
    for idx in product(range(len(shifts)),repeat=dim):
        g = tuple(map(int,tested[idx]))
        D = discriminant(g)
        z = tuple(s+shifts[i] for i in idx)
        if smallest is None or D < smallest[0]:
            smallest = (D,sizes(z),g)
        if D == 0:
            zero += 1
        if D < 0:
            if not negative:
                assert g == gamma(sizes(z))
                kernel_check(sizes(z),g)
                print("COUNTEREXAMPLE sizes, G ascending, discriminant:",sizes(z),g,D)
            negative += 1
    print("integer tests, negative, zero, minimum:",len(shifts)**dim,negative,zero,smallest)

    # Seek a proof for all integer sizes, not just for the tested grid.
    # G is a sum of Newton coefficient polynomials times products of
    # nonnegative binomials. The constant-index Newton weight is always 1.
    polys = [tuple(map(int,v)) for v in C.reshape(-1,h+1) if any(v)]
    assert polys[0] == baseg
    print("nonzero Newton polynomials:",len(polys))
    points = sorted({Fraction(0)} | {Fraction(i,j) for i in range(1,97) for j in range(1,129)})
    uniform = []
    for t in points:
        a,b = -t.numerator,t.denominator
        weights = [a**i*b**(h-i) for i in range(h+1)]
        vals = [sum(u*v for u,v in zip(row,weights)) for row in polys]
        sign = (vals[0]>0)-(vals[0]<0)
        if sign and all(sign*y>=0 for y in vals):
            uniform.append((sign,t,min(sign*y for y in vals),sign*vals[0],vals.count(0)))
    cert = []
    for sign,group in groupby(uniform,key=lambda e:e[0]):
        e = min(group,key=lambda e:(e[1].numerator+e[1].denominator,e[1]))
        cert.append((str(-e[1]),sign,e[2],e[3],e[4]))
    print("common sign witnesses (argument, sign, min signed scaled Newton coeff, signed base, zeros):",cert)
    print("all-size root separation:",len(cert)>=h+1,flush=True)

for rank in (6,7):
    experiment(rank)
```
