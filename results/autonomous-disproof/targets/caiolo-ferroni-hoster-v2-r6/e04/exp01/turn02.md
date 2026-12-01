```python
from itertools import combinations, permutations, product, combinations_with_replacement
from functools import lru_cache
from math import comb, log2
from fractions import Fraction
from time import monotonic
import numpy as np
import sympy as sp

E = tuple(combinations(range(4), 2))
perms = tuple(permutations(range(4)))
edge_maps = tuple(tuple(E.index(tuple(sorted((p[i], p[j])))) for i,j in E) for p in perms)
comp = tuple(tuple(i for i in range(4) if i not in e) for e in E)
y = sp.Symbol("y")

def orbits(k):
    def generate(ds):
        i = len(ds)
        if i == 6:
            if all(ds <= tuple(ds[j] for j in g) for g in edge_maps):
                yield ds
            return
        limit = min([k]+[k-d for j,d in enumerate(ds) if set(E[j]) & set(E[i])])
        for z in range(limit+1):
            yield from generate(ds+(z,))
    return list(generate(()))

def engine(k):
    r = 2*k
    bits = 240
    X = 1 << bits
    C = [(-1)**d * ((X**(d+1)-1)//(X-1)) for d in range(r+1)]
    Hwt = [0]+[(-1)**(d+1)*((X**d-1)//(X-1)) for d in range(1,r+1)]
    boolean = [1]
    for v in range(1,r):
        boolean.append(-sum(comb(v,b)*boolean[b]*C[v-b] for b in range(v)))

    @lru_cache(None)
    def conv(A,B):
        out = [0]*(len(A)+len(B)-1)
        for i,a in enumerate(A):
            for j,b in enumerate(B):
                out[i+j] += a*b
        return tuple(out)

    @lru_cache(None)
    def single(W):
        # F* for U_(k,n) x Boolean(v); W[a] weights the last partial subset.
        S = []
        for v in range(k):
            z = sum(comb(v,b)*W[a]*boolean[a+b]*C[k+v-a-b]
                    for b in range(v+1) for a in range(k))
            S.append(-z-sum(comb(v,b)*S[b]*C[v-b] for b in range(v)))
        return tuple(S)

    @lru_cache(None)
    def local(A,B,d):
        if not d:
            return ()
        t = r-d
        ab = conv(A,B)
        SA, SB = single(A), single(B)
        def old(u,b):
            z = ab[u]*boolean[u+b] if u < len(ab) else 0
            if u >= k:
                z += B[u-k]*SA[u-k+b] + A[u-k]*SB[u-k+b]
            return z
        F, correction = [], []
        for v in range(d):
            # Lower interval of the two full blocks and v outside elements.
            z = sum(comb(v,b)*old(u,b)*C[t+v-u-b]
                    for b in range(v+1) for u in range(t))
            F.append(-z-sum(comb(v,b)*F[b]*C[v-b] for b in range(v)))
            correction.append(Hwt[d-v]*F[v] -
                              sum(Hwt[r-u-v]*old(u,v) for u in range(t,r-v)))
        return tuple(correction)

    def decode(p):
        h = []
        for _ in range(r):
            a = (p+X//2) % X - X//2
            h.append(a)
            p = (p-a)//X
        assert p == 0 and h == h[::-1]
        g = []
        for i in range(k):
            g.append(h[i]-sum(g[j]*comb(r-1-2*j,i-j) for j in range(i)))
        return tuple(g)

    @lru_cache(None)
    def terms(W):
        fours = conv(conv(W[0],W[1]),conv(W[2],W[3]))
        base = sum(fours[j]*boolean[j]*Hwt[r-j] for j in range(r))
        for i in range(4):
            O = [W[j] for j in range(4) if j != i]
            q = conv(conv(O[0],O[1]),O[2])
            base += sum(q[v]*single(W[i])[v]*Hwt[k-v] for v in range(k))
        rows = []
        for (i,j),(a,b) in zip(E,comp):
            outside = conv(W[a],W[b])
            rows.append(tuple(sum(c*outside[v] for v,c in enumerate(local(W[i],W[j],d)))
                              for d in range(k+1)))
        return base,tuple(rows)
    return terms,decode

def parts(k,n,terms):
    return terms(tuple(tuple(comb(ni,a) for a in range(k)) for ni in n))

def homogeneous_value(g,p):
    a,b = p.numerator,p.denominator
    return sum(c*a**i*b**(len(g)-1-i) for i,c in enumerate(g))

start = monotonic()
for k in (5,6,7):
    Ds = orbits(k)
    terms,decode = engine(k)
    sizes = [k,2*k,8*k]
    b,R = parts(k,(k,)*4,terms)
    u = k//2+1
    v = k-u
    ds = (u,v,v,v,v,u)
    g = decode(b+sum(row[d] for row,d in zip(R,ds)))
    assert g[0] == {5:88592,6:1271420,7:19806406}[k]
    # Floats only nominate rational separators. All subsequent signs are exact.
    rr = sorted(-z.real for z in np.roots(g[::-1]))
    cuts = [Fraction(0)] + [-Fraction(2)**round((log2(a)+log2(b))/2)
                           for a,b in zip(rr,rr[1:])]
    print("k",k,"defect orbits",len(Ds),"gamma sign probes from zero",cuts,flush=True)
    tested = missed = bad = 0
    worst = [None]*len(cuts)
    for n in sorted(product(sizes,repeat=4),key=lambda n:(len(set(n)),n)):
        b,R = parts(k,n,terms)
        for ds in Ds:
            stabilizer = [p for p,em in zip(perms,edge_maps) if all(ds[j]==ds[h] for j,h in enumerate(em))]
            if any(tuple(n[j] for j in p)<n for p in stabilizer):
                continue
            g = decode(b+sum(row[d] for row,d in zip(R,ds)))
            vals = [(-1)**i * homogeneous_value(g,c) for i,c in enumerate(cuts)]
            vals.append(g[-1])
            tested += 1
            if min(vals) <= 0:
                missed += 1
                P = sp.Poly.from_list(g[::-1],y,domain=sp.QQ)
                sq = P.sqf_part()
                if sq.count_roots(-sp.oo,0) != sq.degree():
                    bad += 1
                    print("CANDIDATE",k,n,ds,g,flush=True)
                    raise SystemExit
            for i,z in enumerate(vals[:-1]):
                if worst[i] is None or z < worst[i]:
                    worst[i] = z
    print("k",k,"joint orbits",tested,"not certified by shared probes",missed,
          "counterexamples",bad,"minimum signed homogeneous evaluations",worst,
          "elapsed",round(monotonic()-start,1),flush=True)
```
