```python
from itertools import product
from functools import lru_cache
from fractions import Fraction
from math import comb, gcd
from collections import Counter
from time import monotonic

A, B, C, D = 3, 12, 48, 192
CH = {A|B, A|C, A|D, B|C, B|D}
layouts = [
    ("Fano", 7, 7, 25),                 # binary points numbered 1,...,7
    ("Vamos AB/AC", 8, A|B, A|C),
    ("Vamos AC/AD", 8, A|C, A|D),
    ("Vamos AC/BC", 8, A|C, B|C),
]

def base_rank(n, S):
    j = S.bit_count()
    if n == 8:
        return 3 if S in CH else min(4, j)
    if j != 3:
        return min(3, j)
    t = 0
    for i in range(7):
        if S >> i & 1:
            t ^= i+1
    return 2 if t == 0 else 3

def prepare(layout, r):
    name, n, L, M = layout
    E = (1 << n)-1
    s = base_rank(n, E)
    k = r-s
    rank = [base_rank(n, S) for S in range(E+1)]
    flats = sorted((S for S in range(E+1) if all(
        rank[S|1<<i] > rank[S] for i in range(n) if not S>>i&1
    )), key=lambda S: (rank[S], S))
    assert len(flats) == (16 if n == 7 else 75), (name, len(flats))
    # The empty base flat is never old, since k>0.
    flats = flats[1:]
    regions = (L&M, L&~M, M&~L, E&~(L|M))
    sizes = [tuple((F&g).bit_count() for g in regions) for F in flats]
    low = [[i for i,G in enumerate(flats[:t]) if G&F == G]
           for t,F in enumerate(flats)]
    levels = [k+rank[F] for F in flats]
    # Exact Kronecker encoding of the x-polynomials. Final coefficients
    # are bounded by 2^(r-1) N^r via the maximal-chain formula.
    bits = 256
    X = 1 << bits
    mask = X-1
    K = [(-1)**d * sum(X**i for i in range(d+1)) for d in range(r+1)]
    Z = [(-X)**d for d in range(r+1)]
    vb = [1]
    for j in range(1, r):
        vb.append(-sum(comb(j,i)*vb[i]*K[j-i] for i in range(j)))
    W = [[vb[j]*K[d-j] for j in range(d)] for d in range(r+1)]
    U = [vb[j]*Z[r-j] for j in range(r)]

    @lru_cache(None)
    def bins(N):
        return tuple(comb(N,j) for j in range(r))

    @lru_cache(None)
    def full_v(N,d):
        return -sum(q*w for q,w in zip(bins(N), W[d]))

    @lru_cache(None)
    def full_b(N):
        return sum(q*w for q,w in zip(bins(N), U))

    def gamma(a,b,c):
        N = [i*a+j*b+h*c+o for i,j,h,o in sizes]
        if N[-1] < r:
            return None
        assert (r-1)+r*N[-1].bit_length() < bits
        old = {}
        for f,(nf,d) in enumerate(zip(N,levels)):
            if nf < d:
                continue
            # removed[j] counts j-subsets with nullity >= k and
            # closure strictly below f. Each such closure is old.
            removed = [0]*r
            val = full_v(nf,d)
            old_b = 0
            for g in low[f]:
                if g not in old:
                    continue
                e,vg,cg = old[g]
                val -= vg*K[d-e]
                if d == r:
                    old_b += vg*Z[r-e]
                for j,q in enumerate(cg,e):
                    removed[j] += q
            val += sum(removed[j]*W[d][j] for j in range(k+1,d))
            if d < r:
                # Triangular Möbius inversion for c(f,j), j >= d.
                cf = tuple(bins(nf)[j]-removed[j] for j in range(d,r))
                assert min(cf) >= 0
                old[f] = d,val,cf
            else:
                h = val + full_b(nf) + old_b - sum(
                    removed[j]*U[j] for j in range(k+1,r))
        assert h > 0
        p = [(h >> (bits*j)) & mask for j in range(r)]
        assert h >> (bits*r) == 0 and p == p[::-1]
        g = []
        for j in range((r+1)//2):
            g.append(p[j]-sum(t*comb(r-1-2*i,j-i) for i,t in enumerate(g)))
        assert min(g) > 0
        return tuple(g)
    return gamma, k, rank[L], sizes[flats.index(L)], sizes[flats.index(M)]

def primitive(p):
    while p and not p[-1]:
        p.pop()
    if not p:
        return []
    d = gcd(*p)
    return [v//d for v in p]

def sturm(g):
    a = primitive(list(g))
    b = primitive([i*g[i] for i in range(1,len(g))])
    seq = [a,b]
    while len(b) > 1:
        t = a[:]
        u = abs(b[-1])
        sign = 1 if b[-1] > 0 else -1
        while len(t) >= len(b):
            shift = len(t)-len(b)
            v = sign*t[-1]
            t = [u*q for q in t]
            for j,q in enumerate(b):
                t[shift+j] -= v*q
            t = primitive(t)
        if not t:
            break
        a,b = b,[-q for q in t]
        seq.append(b)
    def variations(vals):
        vals = [q>0 for q in vals if q]
        return sum(u!=v for u,v in zip(vals,vals[1:]))
    return (variations([p[-1]*(-1)**(len(p)-1) for p in seq]),
            variations([p[0] for p in seq]), len(seq[-1])-1)

def scaled_eval(g,a,b):
    # b^deg Gamma(-a/b), in integers
    v, bp = g[-1], 1
    for t in reversed(g[:-1]):
        bp *= b
        v = -a*v + bp*t
    return v

grid = sorted({Fraction(i,2**p) for i in range(1,32,2) for p in range(19)})
t0 = monotonic()
for r in (7,9,11,13):
    d = (r-1)//2
    signs = {z:None for z in grid}
    best = None
    for layout in layouts:
        gamma,k,line_rank,ls,ms = prepare(layout,r)
        vals = sorted(set(range(1,k+2)) | {2*k+1,97})
        stats, transitions = Counter(), Counter()
        cache = {}
        for a,b,c in product(vals, repeat=3):
            g = gamma(a,b,c)
            if g is None:
                continue
            if g not in cache:
                v = sturm(g)
                cache[g] = v
                if v != (d,0,0):
                    print("INVESTIGATE",layout[0],r,k,(a,b,c),g,v,flush=True)
                    raise SystemExit
                for z,oldsign in list(signs.items()):
                    q = scaled_eval(g,z.numerator,z.denominator)
                    sg = (q>0)-(q<0)
                    if not sg or (oldsign is not None and oldsign!=sg):
                        del signs[z]
                    else:
                        signs[z] = sg
                ratio = min(Fraction(g[i]**2,g[i-1]*g[i+1]) for i in range(1,d))
                if best is None or ratio < best[0]:
                    best = (ratio,layout[0],(a,b,c))
            stats[cache[g]] += 1
            Lold, Mold = (sum(x*y for x,y in zip(sz,(a,b,c,1)))>=k+line_rank
                          for sz in (ls,ms))
            transitions[int(Lold)+int(Mold)] += 1
            if r==7 and (a,b,c)==(1,2,1):
                print("sample",layout[0],r,(a,b,c),"old",Lold,Mold,"gamma",g)
            if r==7 and layout[1]==7 and (a,b,c)==(1,1,1):
                assert g==(1,114,720,272)
        print(layout[0],"r",r,"grid",vals,"Sturm",dict(stats),
              "0/1/2 chosen flats old",[transitions[i] for i in range(3)],
              "distinct gamma",len(cache),flush=True)
    runs = []
    for z,sg in sorted(signs.items()):
        if not runs or runs[-1][0]!=sg:
            runs.append((sg,[]))
        runs[-1][1].append(z)
    print("r",r,"common sign runs at positive z for Gamma(-z)",
          [(sg,str(zs[0]),str(zs[-1]),str(min(zs,key=lambda t:t.numerator+t.denominator)))
           for sg,zs in runs], "minimum adjacent ratio",best,
          "elapsed",round(monotonic()-t0,1),flush=True)
```
