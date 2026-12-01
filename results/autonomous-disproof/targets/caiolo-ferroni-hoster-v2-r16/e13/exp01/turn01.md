```python
from math import comb
from functools import cache
from fractions import Fraction
from collections import Counter

CAP = 40
QS = (2, 3, 4, 5, 8)

def levels(weights):
    # W_j sums (D^-1)_{0,F} over the rank-j flats.
    # At a new top of rank R, H_R = sum_{j<R} (-1)^(R-j+1) [R-j]_x W_j.
    # z_R is the analogous sum with x^(R-j) replacing [R-j]_x.
    # Thus F_R=(D^-1)_{0,top}=H_R+z_R.
    h, z = [], [0]
    for w in weights:
        v = [a-b for a, b in zip(w, z, strict=True)]
        h = [a-b for a, b in zip(v, h+[0], strict=True)]
        z = [0]+v
        yield h, [a+b for a, b in zip(h+[0], z, strict=True)]

boolean = [[1]]
for n in range(1, CAP):
    w = [[comb(n,j)*v for v in boolean[j]] for j in range(n)]
    boolean.append(list(levels(w))[-1][1])

@cache
def gamma_basis(d):
    return tuple(tuple(comb(d-2*i,j) for j in range(d-2*i+1))
                 for i in range(d//2+1))

def gamma(h):
    assert h == h[::-1]
    a = h.copy()
    g = []
    for i, row in enumerate(gamma_basis(len(h)-1)):
        c = a[i]
        g.append(c)
        for j, v in enumerate(row):
            a[i+j] -= c*v
    assert not any(a) and g[0] > 0
    while g[-1] == 0:
        g.pop()
    return tuple(g)

def monic_bounds(p, S):
    den = p[-1]
    return ([(v*S)//den for v in p], [-((-v*S)//den) for v in p])

def certify_sturm_signs(g, bits):
    # Exact integer enclosures for the monic Sturm chain, scaled by S.
    # Only divide a chain member by its leading coefficient after proving
    # that coefficient positive. A positive final constant proves square-freeness.
    if min(g) <= 0:
        return False
    if len(g) <= 2:
        return True
    S = 1 << bits
    al, au = monic_bounds(g, S)
    bl, bu = monic_bounds([i*g[i] for i in range(1,len(g))], S)
    while len(bl) > 1:
        cl, cu = al[-2]-bu[-2], au[-2]-bl[-2]
        if cl < 0:
            return False
        # The negative remainder is x*B + c*B - A, c=A[-2]-B[-2].
        lo = [(l-a)*S+cl*b for l,a,b in zip([0]+bl,au,bl)][:len(bl)-1]
        hi = [(u-a)*S+cu*b for u,a,b in zip([0]+bu,al,bu)][:len(bu)-1]
        if min(lo) <= 0:
            return False
        al, au = bl, bu
        bl = [(v*S)//hi[-1] for v in lo[:-1]]+[S]
        bu = [-((-v*S)//lo[-1]) for v in hi[:-1]]+[S]
    return True

def variations(signs):
    s = [a > 0 for a in signs if a]
    return sum(a != b for a,b in zip(s,s[1:]))

@cache
def sturm(g):
    d = len(g)-1
    for bits in (128, 256, 512, 1024):
        if certify_sturm_signs(g, bits):
            return d, d, 0, bits
    from sympy import Poly, symbols, ZZ
    t = symbols("t")
    p = Poly.from_list(g[::-1], gens=t, domain=ZZ).sqf_part()
    seq = [p]
    if p.degree():
        seq.append(p.diff())
    while seq[-1].degree() > 0:
        b = seq[-1]
        r = -seq[-2].prem(b if b.LC() > 0 else -b)
        assert not r.is_zero
        seq.append(r.primitive()[1])
    vm = variations([p.LC()*(-1)**p.degree() for p in seq])
    vz = variations([p.TC() for p in seq])
    return int(seq[0].degree()), vm, vz, "exact PRS"

def run():
    totals, methods, samples = Counter(), Counter(), {}
    rank5min = None
    for q in QS:
        size = [(q**a-1)//(q-1) for a in range(11)]
        ga = [[1]]
        span = []
        for b in range(11):
            if b:
                ga.append([1]+[ga[b-1][a-1]+q**a*ga[b-1][a]
                               for a in range(1,b)]+[1])
            span.append([comb(size[b],s)-sum(ga[b][a]*span[a][s] for a in range(b))
                         for s in range(CAP)])
            assert min(span[b]) >= 0
        # Möbius inversion here counts spanning subsets in a fixed b-space.
        # Independent flats have Boolean lower intervals. All other proper
        # flats are full projective subspaces, so their lower intervals recur.
        thresholds = [size[j]-j for j in range(2,10)]
        order = sorted(range(1,41), key=lambda k: (min(abs(k-t) for t in thresholds),k))
        counts = Counter()
        for k in order:
            full = {}
            for b in range(1,11):
                r = min(size[b], b+k, CAP)
                w = []
                for s in range(r):
                    multiplicity = sum(ga[b][a]*span[a][s] for a in range(b+1)
                                       if s-a < k or s == size[a] == a+k)
                    w.append([multiplicity*v for v in boolean[s]])
                for a, f in full.items():
                    j = a+k
                    if j < r:
                        w[j] = [v+ga[b][a]*u for v,u in zip(w[j],f,strict=True)]
                for R,(h,f) in enumerate(levels(w),1):
                    if b < 5 or k > size[b] or R < 5:
                        continue
                    g = gamma(h)
                    sqdeg, vm, vz, method = sturm(g)
                    methods[method] += 1
                    counts["tested"] += 1
                    nonuniform = R-next(a for a,n in enumerate(size) if n >= R) > k
                    counts["nonuniform"] += int(nonuniform)
                    counts["repeated_gamma"] += int(sqdeg < len(g)-1)
                    if vm-vz != sqdeg:
                        print("CANDIDATE (q,m,k,R)", (q,b,k,R), "H ascending", h,
                              "gamma ascending", g, "square-free degree, variations",
                              (sqdeg,vm,vz), flush=True)
                        return
                    if q == 2 and b == 6 and k in (3,4,5) and R == 9:
                        samples[k] = (g, (vm,vz))
                    if nonuniform and R == 5 and len(g) == 3:
                        value = Fraction(g[1]**2,4*g[0]*g[2])
                        entry = (value,(q,b,k,R),g)
                        if rank5min is None or entry < rank5min:
                            rank5min = entry
                if size[b] > b+k and b+k < CAP:
                    full[b] = f
        print("q =", q, dict(counts), flush=True)
        totals.update(counts)
    print("TOTAL", dict(totals), "distinct gamma polynomials", sturm.cache_info().currsize)
    print("Sturm methods (integer enclosure bits or exact PRS)", dict(methods))
    print("q=2,m=6,R=9; threshold k=[3]-3=4; (gamma ascending, variations)",
          sorted(samples.items()))
    print("minimum nonuniform rank-five B^2/(4AC), parameters, gamma", rank5min)

run()
```
