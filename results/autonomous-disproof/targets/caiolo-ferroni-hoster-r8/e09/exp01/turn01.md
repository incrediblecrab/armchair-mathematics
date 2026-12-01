```python
from itertools import product
from functools import cache
from collections import Counter
from math import comb
import numpy as np
import sympy as sp

z = sp.Symbol("z")
e1, e2, e3 = (1,0,0), (0,1,0), (0,0,1)
one = (e1, e2, (1,1,0), e3)
arrangements = {
    "control": (e1, e2, e3, (1,1,1)),
    "one": one,
    "two": one + ((1,0,1),),
}

@cache
def gauss(q, n, k):
    if not 0 <= k <= n:
        return 0
    if k == 0 or k == n:
        return 1
    return gauss(q,n-1,k-1) + q**k * gauss(q,n-1,k)

def rank_mod(rows, q):
    a = [list(v) for v in rows]
    r = 0
    for j in range(3):
        h = next((h for h in range(r,len(a)) if a[h][j] % q), None)
        if h is None:
            continue
        a[r], a[h] = a[h], a[r]
        inv = pow(a[r][j] % q, -1, q)
        for h in range(r+1,len(a)):
            c = a[h][j]*inv % q
            a[h] = [(u-c*v) % q for u,v in zip(a[h],a[r])]
        r += 1
    return r

def trace_data(q, normals):
    p = len(normals)
    full = (1 << p)-1
    ranks = [rank_mod([v for i,v in enumerate(normals) if k >> i & 1], q)
             for k in range(full+1)]

    def upper(l, S, m):
        f = [gauss(q,3-ranks[k]-l,m-l) if k & S == k else 0
             for k in range(full+1)]
        for i in range(p):
            for k in range(full+1):
                if not k >> i & 1:
                    f[k] -= f[k | (1 << i)]
        assert min(f) >= 0 and sum(f) == gauss(q,3-l,m-l)
        return {k:c for k,c in enumerate(f) if c}

    types = [(m,U) for m in range(4) for U in upper(0,full,m)]
    moves = {(l,S,m):upper(l,S,m) for l,S in types for m in range(l,4)}

    # Check every conditional signature count against the actual subspaces of T.
    pts = [v for v in product(range(q),repeat=3)
           if next((a for a in v if a),0) == 1]
    def plane(n):
        return sum(1 << j for j,v in enumerate(pts)
                   if sum(a*b for a,b in zip(n,v)) % q == 0)
    marks = list(map(plane,normals))
    spaces = [[0], [1 << j for j in range(len(pts))],
              list(map(plane,pts)), [(1 << len(pts))-1]]
    def sig(A):
        return sum(1 << i for i,D in enumerate(marks) if A & D == A)
    for l,row in enumerate(spaces):
        for A in row:
            for m in range(l,4):
                assert Counter(sig(B) for B in spaces[m] if A & B == A) == moves[l,sig(A),m]
    return types, moves

def polynomials(q, normals):
    p = len(normals)
    types, moves = trace_data(q,normals)
    full = (1 << p)-1
    shape = (4,)*p
    sums = np.indices(shape).sum(axis=0).ravel()
    ix = [np.flatnonzero(sums == a) for a in range(3*p+1)]
    rmax = 3+3*p
    N = q*q+q+1 + p*q*q*(q**3-1)
    # Every partial chain extends to a maximal flag; at most N^r maximal
    # flags, 2^r subchains per flag, and B-weight coefficient norm <= 2^r.
    bits = rmax*(4*N).bit_length()+2
    X = 1 << bits
    top = types.index((3,0))
    incoming = [[(i,moves[l,S,m][U]) for i,(l,S) in enumerate(types)
                 if l <= m and U in moves[l,S,m]] for m,U in types]
    factors = []
    for m,U in types:
        fac = []
        for i in range(p):
            entries = []
            for b in (3,2,1):
                for a in range(b):
                    v = q**((3-m)*(b-a))
                    if a == 0 and U >> i & 1:
                        v -= q**((2-m)*b)
                    entries.append((b,a,gauss(q,b,a)*v))
            fac.append(entries)
        factors.append(fac)

    # F = B^{-1}; solve F B = I forward. Each entry aggregates F_{0s}
    # over traces and maps with FIXED projection subspaces of dimensions a.
    # Thus a fixed target projection of dimension b has [b choose a] sources.
    pending = [np.zeros(shape,dtype=object) for _ in types]
    pending[types.index((0,full))].flat[0] = X-1
    H = np.zeros(shape,dtype=object)
    for k in range(rmax+1):
        layer = {}
        for i,(l,S) in enumerate(types):
            if 0 <= k-l <= 3*p:
                I = ix[k-l]
                F, rem = np.divmod(pending[i].ravel()[I], X-1) if False else (
                    pending[i].ravel()[I] // (X-1), pending[i].ravel()[I] % (X-1))
                assert not np.any(rem)
                layer[i] = np.zeros(shape,dtype=object)
                layer[i].ravel()[I] = F
        for t,(m,U) in enumerate(types):
            src = [(i,c) for i,c in incoming[t] if i in layer]
            if not src:
                continue
            v = np.zeros(shape,dtype=object)
            for i,c in src:
                v += layer[i] if c == 1 else c*layer[i]
            for i,entries in enumerate(factors[t]):
                w = np.moveaxis(v,i,0)
                for b,a,c in entries:
                    w[b] += w[a] if c == 1 else c*w[a]
            for s in range(max(0,k-m),3*p+1):
                d = m+s-k
                I = ix[s]
                u = v.ravel()[I]
                if d:
                    y = (u << (bits*(d+1))) - u
                    pending[t].ravel()[I] += y if d % 2 else -y
                if t == top:
                    y = u << (bits*d)
                    H.ravel()[I] += -y if d % 2 else y

    out = {}
    for n in product(range(4),repeat=p):
        D = 2+sum(n)
        value = int(H[n])
        h = tuple((value >> (bits*j)) & (X-1) for j in range(D+1))
        assert value >> (bits*(D+1)) == 0 and h == h[::-1] and h[0] > 0
        g = []
        for i in range(D//2+1):
            g.append(h[i]-sum(c*comb(D-2*j,i-j) for j,c in enumerate(g)))
        assert min(g) >= 0
        assert all(h[k] == sum(c*comb(D-2*j,k-j) for j,c in enumerate(g)
                               if 0 <= k-j <= D-2*j) for k in range(D+1))
        while g[-1] == 0:
            g.pop()
        out[n] = (h,tuple(g))
    assert out[(0,)*p][1] == (q**3,q*q+q)
    return out

def canon(name,n):
    if name == "control":
        return tuple(sorted(n))
    if name == "one":
        return tuple(sorted(n[:3])) + (n[3],)
    a,b = sorted((tuple(sorted(n[1:3])),tuple(sorted(n[3:5]))))
    return (n[0],)+a+b

def poly(c):
    return sp.Poly(list(reversed(c)),z,domain=sp.ZZ)

def sturm(P):
    S = [P.primitive()[1]]
    if P.degree():
        S.append(P.diff().primitive()[1])
        while True:
            B = S[-1]
            C = -S[-2].prem(B if B.LC() > 0 else -B)
            if C.is_zero:
                break
            S.append(C.primitive()[1])
    inf = [int(sp.sign(A.LC()))*(-1)**A.degree() for A in S]
    zero = [int(sp.sign(A.TC())) for A in S]
    def var(s):
        s = [a for a in s if a]
        return sum(a != b for a,b in zip(s,s[1:]))
    return var(inf),var(zero),inf,zero

def gap_bounds(P):
    intervals = P.intervals(eps=sp.Rational(1,10**12))
    roots = [(-sp.Rational(b),-sp.Rational(a)) for (a,b),m in reversed(intervals)]
    assert len(roots) == P.degree() and all(0 < a <= b for a,b in roots)
    return (min(c/b for (a,b),(c,d) in zip(roots,roots[1:])),
            min(d/a for (a,b),(c,d) in zip(roots,roots[1:])))

def compare(new,old):
    return "narrower" if new[1] < old[0] else "wider" if old[1] < new[0] else "unresolved"

for q in (2,3,5):
    gaps = {}
    for name,normals in arrangements.items():
        data = polynomials(q,normals)
        reps = sorted({canon(name,n) for n in product((1,2,3),repeat=len(normals))})
        assert all(data[n] == data[canon(name,n)] for n in data)
        counts = Counter()
        for n in reps:
            h,g = data[n]
            P = poly(g)
            Q = P.sqf_part()
            vi,v0,_,_ = sturm(Q)
            counts[(P.degree(),Q.degree(),vi,v0)] += 1
            if vi-v0 != Q.degree() or Q.TC() == 0:
                A = poly(h)
                m0 = 0
                while A.TC() == 0:
                    m0 += 1
                    A = A.exquo(poly((0,1)))
                C = A.sqf_part()
                print("DEFICIT",q,name,normals,n,"H ascending",h,"Gamma ascending",g,
                      "H zero multiplicity",m0,"remaining square-free H descending",C.all_coeffs(),
                      "Sturm(V-inf,V0,signs-inf,signs0)",sturm(C),flush=True)
                raise SystemExit
            if Q.degree() == P.degree():
                gaps[name,n] = gap_bounds(P)
        print("q,arrangement,orbits",q,name,len(reps),
              "(degGamma,sqfreeDeg,V-inf,V0):counts",sorted(counts.items()),
              "unit-branch Gamma ascending",data[(1,)*len(normals)][1],flush=True)
        cand = [(n,gaps[name,n]) for n in reps if (name,n) in gaps]
        n,(lo,hi) = min(cand,key=lambda item:item[1][1])
        certified_min = all(hi < L for nn,(L,U) in cand if nn != n)
        print("smallest adjacent Gamma magnitude ratio: dims, bounds/10^9, certified minimizer",
              n,(int(sp.floor(lo*10**9)),int(sp.ceiling(hi*10**9))),certified_min,flush=True)
    paired = Counter(compare(gaps[name,n],gaps["control",tuple(sorted(n))])
                     for name,n in gaps if name == "one")
    swaps = set()
    for name,n in gaps:
        if name != "two":
            continue
        for i in range(1,5):
            if n[i] > n[0]:
                v = list(n)
                v[0],v[i] = v[i],v[0]
                swaps.add((n,canon("two",tuple(v))))
    shared = Counter(compare(gaps["two",b],gaps["two",a]) for a,b in swaps)
    print("q",q,"one triple vs matched control",dict(paired),
          "larger branch moved to shared mark at fixed multiset",dict(shared),flush=True)
```
