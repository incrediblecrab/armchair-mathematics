```python
from collections import Counter
from functools import cache
from itertools import accumulate
from math import comb, gcd
from time import monotonic
import gc

@cache
def gaussian(q, n, j):
    if j < 0 or j > n:
        return 0
    if j == 0 or j == n:
        return 1
    return gaussian(q, n-1, j-1) + q**j * gaussian(q, n-1, j)

def model(q, d):
    Q = q**d

    @cache
    def cores(b, c):
        out = []
        for u in range(b+1):
            m = min(u, c)
            N = [0]*(m+1)
            for j in range(m, -1, -1):
                N[j] = (gaussian(q, c, j)*gaussian(Q, b-j, u-j)
                        - sum(gaussian(q, l, j)*N[l] for l in range(j+1, m+1)))
                assert N[j] >= 0
                if N[j]:
                    out.append((u, j, N[j]))
            assert sum(N) == gaussian(Q, b, u)
        return out

    @cache
    def qp(e):
        return q**e

    def children(a, b, c):
        for v in range(a+1):
            g = gaussian(q, a, v)
            for u, j, count in cores(b, c):
                yield (v, u, j), count*g*qp(v*(c-j))

    @cache
    def polys(a, b, c):
        n = a+b
        if not n:
            return (1,), (1,)
        if a == 0 and c != b:
            return polys(0, b, b)
        # Row s aggregates the first half of the symmetric Q^{-1} polynomials.
        rows = [[0]*(s//2+1) for s in range(n)]
        for (v, u, j), count in children(a, b, c):
            s = v+u
            if s == n:
                assert (v,u,j) == (a,b,c) and count == 1
                continue
            f = polys(v,u,j)[0]
            row = rows[s]
            for i in range(len(row)):
                row[i] += count*f[i]
        diff, z = [0]*(n+2), [0]*(n+1)
        for s, row in enumerate(rows):
            gap = n-s
            sign = 1 if gap % 2 else -1
            for i, val in enumerate(row + row[:(s+1)//2][::-1]):
                t = sign*val
                diff[i] += t
                diff[i+gap+1] -= t
                z[i+gap] -= t
        f = tuple(accumulate(diff[:-1]))
        h = tuple(i+j for i,j in zip(f,z))
        assert f == f[::-1] and h[-1] == 0
        h = h[:-1]
        assert h == h[::-1]
        return f, h

    return children, polys

def direct_check():
    # GF(4) = GF(2)[t]/(t^2+t+1); two bits per coordinate.
    mul = ((0,0,0,0),(0,1,2,3),(0,2,3,1),(0,3,1,2))
    def scale(p, m):
        return sum(mul[m][(p >> (2*i)) & 3] << (2*i) for i in range(4))
    rat = {sum(((z >> i) & 1) << (2*i) for i in range(4)) for z in range(16)}
    points = {min(scale(p,m) for m in (1,2,3)) for p in (rat | set(range(16)))-{0}}
    lines = {p: tuple(scale(p,m) for m in range(4)) for p in points}
    flats = [frozenset({0})]
    seen = set(flats)
    for W in flats:
        for p, line in lines.items():
            if p not in W:
                T = frozenset(x ^ y for x in W for y in line)
                if T not in seen:
                    seen.add(T)
                    flats.append(T)
    flats.sort(key=len)
    ranks = [(len(W).bit_length()-1)//2 for W in flats]
    def typ(W, r):
        B = W.intersection(range(16))
        b = (len(B).bit_length()-1)//2
        c = len(B & rat).bit_length()-1
        return r-b,b,c
    types = list(map(typ, flats, ranks))
    below = [[i for i in range(j+1) if flats[i] <= W] for j,W in enumerate(flats)]
    children, polys = model(2,2)
    mu, H = [], []
    for j, sub in enumerate(below):
        assert Counter(types[i] for i in sub) == dict(children(*types[j]))
        m = {j:1}
        for i in sub[:-1]:
            m[i] = -sum(mu[u].get(i,0) for u in sub[:-1])
        mu.append(m)
        h = [0]*ranks[j] if j else [1]
        for i in sub[:-1]:
            gap = ranks[j]-ranks[i]
            ker = [0]*(gap+1)
            for u in sub:
                if i in mu[u]:
                    ker[ranks[u]-ranks[i]] += (-1)**gap * mu[u][i]
            assert sum(ker) == 0
            for v, neg_bar_coefficient in enumerate(accumulate(ker[:-1])):
                for w, coeff in enumerate(H[i]):
                    h[v+w] -= neg_bar_coefficient*coeff
        H.append(tuple(h))
        assert H[-1] == polys(*types[j])[1]
    print("DIRECT (q,d,r,k)=(2,2,4,2): points, rank counts, comparable pairs, H ascending:",
          len(points), sorted(Counter(ranks).items()), sum(map(len,below)), H[-1], flush=True)

def gamma(h):
    D = len(h)-1
    g = []
    for i in range(D//2+1):
        g.append(h[i]-sum(v*comb(D-2*j,i-j) for j,v in enumerate(g)))
    while g and not g[-1]:
        g.pop()
    assert g and g[0] > 0
    return g

def primitive(p):
    p = list(p)
    while p and not p[-1]:
        p.pop()
    if not p:
        return []
    content = gcd(*p)
    return [v//content for v in p]

def sturm(p):
    seq = [primitive(p)]
    der = primitive([i*v for i,v in enumerate(seq[0]) if i])
    if der:
        seq.append(der)
    while len(seq[-1]) > 1:
        b = seq[-1]
        if b[-1] < 0:
            b = [-v for v in b]
        a = seq[-2][:]
        while len(a) >= len(b):
            shift = len(a)-len(b)
            g = gcd(a[-1], b[-1])
            m, n = b[-1]//g, a[-1]//g
            a = [m*v for v in a]
            for i,v in enumerate(b):
                a[shift+i] -= n*v
            while a and not a[-1]:
                a.pop()
        if not a:
            break
        seq.append(primitive([-v for v in a]))
    def variations(vals):
        signs = [v > 0 for v in vals if v]
        return sum(a != b for a,b in zip(signs,signs[1:]))
    return (len(seq[-1])-1,
            tuple(variations(vals) for vals in (
                [p[-1]*(-1)**(len(p)-1) for p in seq],
                [p[0] for p in seq], [p[-1] for p in seq])))

def count_gamma(g):
    gd, vs = sturm(g)
    if gd == 0:  # The entire primitive polynomial is its sole square-free layer.
        return vs[0]-vs[1], gd, [(1,len(g)-1,vs)]
    from sympy import Poly, Symbol
    t = Symbol("t")
    layers = []
    neg = 0
    for p,m in Poly.from_list(g[::-1],t).sqf_list()[1]:
        a = [int(x) for x in reversed(p.all_coeffs())]
        gd2,v = sturm(a)
        assert gd2 == 0
        layers.append((m,len(a)-1,v))
        neg += m*(v[0]-v[1])
    return neg, gd, layers

def scan():
    start = monotonic()
    direct_check()
    total = nroots = repeated = 0
    for q in (2,3):
        for d in range(2,9):
            children, polys = model(q,d)
            field_n = 0
            for r in range(7,25):
                for k in range(2,r):
                    if monotonic()-start > 255:
                        print("PAUSE before (q,d,r,k)", (q,d,r,k),
                              "completed",total,"negative roots",nroots,
                              "nonsquarefree H",repeated, flush=True)
                        return
                    h = polys(r-k,k,k)[1]
                    g = gamma(h)
                    neg, gd, layers = count_gamma(g)
                    minus_one = r-1-2*(len(g)-1)
                    nonpositive = 2*neg + minus_one  # g(0)=h(0)>0
                    if nonpositive != r-1:
                        print("FAIL (q,d,r,k)", (q,d,r,k), "H ascending",h,
                              "gamma ascending",g,"square-free Sturm layers",layers,
                              "multiplicity at -1",minus_one,"at 0",0,
                              "nonpositive with multiplicities",nonpositive, flush=True)
                        return
                    if (q,d,r,k) == (2,2,7,3):
                        print("SAMPLE", (q,d,r,k), "H",h,"gamma",g,"layers",layers, flush=True)
                    total += 1
                    field_n += 1
                    nroots += nonpositive
                    repeated += int(gd > 0 or minus_one > 1)
            print("PASS q,d",q,d,"cases",field_n,"cumulative",total,
                  "nonsquarefree H",repeated,"elapsed",round(monotonic()-start,1), flush=True)
            del children, polys
            gc.collect()
    print("COMPLETE cases, negative roots with multiplicity, nonsquarefree H:",
          total,nroots,repeated, flush=True)

scan()
```
