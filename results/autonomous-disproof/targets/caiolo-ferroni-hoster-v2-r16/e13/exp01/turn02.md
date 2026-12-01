```python
from math import comb
from functools import cache
from collections import Counter

# Extend the same threshold test in two directions: more projective dimensions
# above a threshold, and thresholds not visible at truncation rank <= 40.
CAP = 100
MS = {5, 6, 7, 8, 9, 10, 12, 16, 24, 32}
QS = (2, 3, 4, 5, 8)

def levels(weights):
    h, z = [], [0]
    for w in weights:
        v = [a-b for a, b in zip(w, z, strict=True)]
        h = [a-b for a, b in zip(v, h+[0], strict=True)]
        z = [0]+v
        yield h, [a+b for a, b in zip(h+[0], z, strict=True)]

boolean = [[1]]
for n in range(1, CAP):
    for _, f in levels(([comb(n,j)*v for v in boolean[j]] for j in range(n))):
        pass
    boolean.append(f)

@cache
def basis(d):
    return [tuple(comb(d-2*i,j) for j in range(d-2*i+1)) for i in range(d//2+1)]

def gamma(h):
    assert h == h[::-1]
    a, g = h.copy(), []
    for i, row in enumerate(basis(len(h)-1)):
        c = a[i]
        g.append(c)
        for j, v in enumerate(row):
            a[i+j] -= c*v
    assert not any(a) and g[0] > 0
    while g[-1] == 0:
        g.pop()
    return g

def interval_sturm(g, bits):
    if min(g) <= 0:
        return False
    S = 1 << bits
    def bounds(p):
        return ([v*S//p[-1] for v in p], [-((-v*S)//p[-1]) for v in p])
    al, au = bounds(g)
    bl, bu = bounds([i*g[i] for i in range(1,len(g))])
    while len(bl) > 1:
        cl, cu = al[-2]-bu[-2], au[-2]-bl[-2]
        if cl < 0:
            return False
        lo, hi = [], []
        for i in range(len(bl)-1):
            lo.append(((bl[i-1] if i else 0)-au[i])*S + cl*bl[i])
            hi.append(((bu[i-1] if i else 0)-al[i])*S + cu*bu[i])
        if min(lo) <= 0:
            return False
        al, au = bl, bu
        bl = [v*S//hi[-1] for v in lo[:-1]]+[S]
        bu = [-((-v*S)//lo[-1]) for v in hi[:-1]]+[S]
    return True

def sturm(g):
    d = len(g)-1
    if d == 0:
        return 0, 0, 0, "constant"
    for bits in (192, 384, 768, 1536, 3072):
        if interval_sturm(g, bits):
            return d, d, 0, bits
    from sympy import symbols, Poly, ZZ
    p = Poly.from_list(g[::-1], gens=symbols('t'), domain=ZZ).sqf_part()
    seq = [p, p.diff()]
    while seq[-1].degree() > 0:
        b = seq[-1]
        r = -seq[-2].prem(b if b.LC() > 0 else -b)
        assert not r.is_zero
        seq.append(r.primitive()[1])
    def variations(xs):
        s = [bool(x > 0) for x in xs if x]
        return sum(a != b for a,b in zip(s,s[1:]))
    return (int(p.degree()), variations([a.LC()*(-1)**a.degree() for a in seq]),
            variations([a.TC() for a in seq]), "exact PRS")

def run():
    totals, methods = Counter(), Counter()
    best = None
    for q in QS:
        size = [(q**a-1)//(q-1) for a in range(max(MS)+1)]
        ga, span = [], []
        for b, n in enumerate(size):
            ga.append([1] if b == 0 else
                      [1]+[ga[b-1][a-1]+q**a*ga[b-1][a] for a in range(1,b)]+[1])
            span.append([comb(n,s)-sum(ga[b][a]*span[a][s] for a in range(b))
                         for s in range(CAP)])
            assert min(span[-1]) >= 0
        th = [size[j]-j for j in range(2,len(size)) if 1 <= size[j]-j <= 81]
        ks = sorted({t+e for t in th for e in (-1,0,1) if t+e >= 1})
        stats = Counter()
        maxR = 0
        for k in ks:
            # First dependent sets have size k+a0+1, where a0 is the
            # first span dimension with room for such a set.
            a0 = next(a for a in range(2,len(size)) if size[a] > a+k)
            full = {}
            for b in range(1,len(size)):
                r = min(size[b], b+k, CAP)
                w = []
                for s in range(r):
                    nb = sum(ga[b][a]*span[a][s]
                             for a in range(max(0,s-k+1),min(b,s)+1))
                    a = s-k
                    if 0 <= a <= b and size[a] == s:
                        nb += ga[b][a]*span[a][s]
                    w.append([nb*v for v in boolean[s]])
                for a, f in full.items():
                    j = a+k
                    if j < r:
                        w[j] = [v+ga[b][a]*u for v,u in zip(w[j],f,strict=True)]
                for R,(h,f) in enumerate(levels(w),1):
                    if b not in MS or k > size[b] or R < max(5,k+a0+1):
                        continue
                    if b <= 10 and k <= 40 and R <= 40:
                        continue
                    g = gamma(h)
                    d = len(g)-1
                    sd, vm, vz, method = sturm(g)
                    stats["tested"] += 1
                    stats["repeated_gamma"] += int(sd != d)
                    stats["k>40"] += int(k > 40)
                    stats["R>40"] += int(R > 40)
                    methods[method] += 1
                    maxR = max(maxR,R)
                    if vm-vz != sd:
                        print("CANDIDATE", (q,b,k,R), "H ascending", h, "gamma ascending",
                              g, "square-free degree, variations", (sd,vm,vz), flush=True)
                        return
                    for i in range(1,d):
                        # Adjacent-coefficient Newton ratio, normalized so the
                        # necessary real-rootedness bound is exactly 1.
                        u = g[i]**2 * i*(d-i)
                        v = g[i-1]*g[i+1]*(i+1)*(d-i+1)
                        if v > 0 and (best is None or u*best[1] < v*best[0]):
                            best = u,v,(q,b,k,R),i,d
                if size[b] > b+k and b+k < CAP:
                    full[b] = f
        print("q", q, "thresholds", th, "max R", maxR, dict(stats), flush=True)
        totals.update(stats)
    print("EXTENSION", dict(totals), "Sturm methods", dict(methods))
    u,v,param,i,d = best
    print("minimum normalized Newton ratio: floor(10^6 * ratio) =", 10**6*u//v,
          "at (q,m,k,R), coefficient index, degree", param,i,d)

run()
```
