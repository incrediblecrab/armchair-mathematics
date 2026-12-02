```python
from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import combinations, product
from math import comb, factorial, floor, log2, sqrt
from random import Random
import numpy as np

def bits(s):
    while s:
        b = s & -s
        yield b.bit_length() - 1
        s -= b

def mask(indices):
    return sum(1 << i for i in indices)

@cache
def arithmetic(n):
    w = (factorial(n) << n).bit_length() + 1
    x = 1 << w
    V = [(-x)**i for i in range(n + 1)]
    D = [(-1)**i * ((x**(i+1)-1)//(x-1)) for i in range(n + 1)]
    return w, V, D

def unpack(n, h):
    d = n - 5
    w = arithmetic(n)[0]
    assert 0 < h < 1 << (w*(d+1))
    a = [(h >> (w*j)) % (1 << w) for j in range(d+1)]
    assert a == a[::-1]
    g = []
    for k in range(d//2+1):
        g.append(a[k] - sum(v*comb(d-2*j, k-j) for j,v in enumerate(g)))
    return tuple(g)

# Nested rank-four primal: |I intersect L| <= 2, |I intersect P| <= 3,
# L subset P. Solve DH*=V on the dual by cyclic-complement orbits.
@cache
def nested(n,l,p):
    sizes = (l,p-l,n-p)
    def rk(a,b,c):
        return min(4,a+b+c,2+b+c,3+c)
    _,V,D = arithmetic(n)
    rows = [[comb(i,j) for j in range(i+1)] for i in range(n+1)]
    old = []
    for a,b,c in product(*(range(v+1) for v in sizes)):
        r = rk(a,b,c)
        if ((a and rk(a-1,b,c)<r) or (b and rk(a,b-1,c)<r)
                or (c and rk(a,b,c-1)<r)):
            continue
        v = a+b+c-r
        sums = [0]*(v+1)
        for i,j,k,t,h in old:
            if i<=a and j<=b and k<=c:
                sums[v-t] += rows[a][i]*rows[b][j]*rows[c][k]*h
        h = V[v] - sum(z*D[i] for i,z in enumerate(sums) if z)
        old.append((a,b,c,v,h))
    assert old[-1][:3] == sizes
    return unpack(n,old[-1][-1])

@cache
def scale(n):
    return factorial(n)**3

# W[l,p] is the Gamma contribution per incidence of an l-point line
# with a p-point plane, multiplied by scale(n). Equal incidence counts
# imply equal primal catenary data, hence equal dual rank-word counts.
@cache
def weight(n,l,p):
    f = Counter()
    f[l,p] += 1
    f[2,p] += comb(p,2)-comb(l,2)
    f[l,l+1] += n-p
    f[2,l+1] += l*(n-p)
    f[2,3] += 3*(comb(n,3)-comb(p,3)-(n-p)*comb(l,2))
    diag = f.pop((l,p))
    v = [scale(n)*u for u in nested(n,l,p)]
    for (i,j),a in f.items():
        if a:
            for k,u in enumerate(weight(n,i,j)):
                v[k] -= a*u
    assert all(u % diag == 0 for u in v)
    return tuple(u//diag for u in v)

@cache
def gamma(n,f):
    v = [0]*((n-5)//2+1)
    for (l,p),a in f:
        for i,u in enumerate(weight(n,l,p)):
            v[i] += a*u
    assert all(u % scale(n) == 0 for u in v)
    return tuple(u//scale(n) for u in v)

def value(g,cut):
    a,b = cut  # argument -a/b; (1,0) means the sign at -infinity
    return sum(v*(-a)**i*b**(len(g)-1-i) for i,v in enumerate(g))

@cache
def separators(n):
    g = nested(n,2,3)
    roots = np.roots(np.array(g[::-1],dtype=float))
    assert all(abs(z.imag)<1e-9 and z.real<0 for z in roots)
    mags = sorted(-z.real for z in roots)
    cuts = [(0,1)]
    for lo,hi in zip(mags,mags[1:]):
        z = sqrt(lo*hi)
        den = 1 << max(0,12-floor(log2(z)))
        f = Fraction(round(z*den),den)
        cuts.append((f.numerator,f.denominator))
    cuts.append((1,0))
    u = [(-1)**i*value(g,c) for i,c in enumerate(cuts)]
    assert min(u)>0 and len(cuts)==len(g)
    return cuts,u

def geometry(q,A):
    def norm(v):
        w = pow(next(x%q for x in v if x%q),-1,q)
        return tuple(x*w%q for x in v)
    dirs = [(1,t) for t in range(q)] + [(0,1)]
    pts = ([(a,b,0,0) for a,b in dirs] + [(0,0,a,b) for a,b in dirs]
           + [(a,b,a,b) for a,b in dirs]
           + [(a,b,(A[0]*a+A[1]*b)%q,(A[2]*a+A[3]*b)%q) for a,b in dirs])
    index = {norm(v):1<<i for i,v in enumerate(pts)}
    assert len(index)==len(pts)
    long = set()
    for i,j in combinations(range(len(pts)),2):
        u,v = pts[i],pts[j]
        L = 1<<j
        for t in range(q):
            L |= index.get(norm(tuple(a+t*b for a,b in zip(u,v))),0)
        if L.bit_count()>=3:
            long.add(L)
    planes = []
    for i in range(4):
        for tail in product(range(q),repeat=3-i):
            normal = (0,)*i+(1,)+tail
            P = mask(j for j,v in enumerate(pts)
                     if sum(a*b for a,b in zip(v,normal))%q==0)
            if P.bit_count()>=4 and not any(P&L==P for L in long):
                planes.append(P)
    return pts,sorted(long),planes

def profiler(q,ext,long,planes):
    s = q+1
    off = 3*s
    E = sum(mask(T) << (j*s) for j,T in enumerate(ext))
    avail = E | (((1<<s)-1)<<off)
    lines = [L for L in long if (L&avail).bit_count()>=3]
    ls = [((L&E).bit_count(),L>>off) for L in lines]
    ps = []
    for P in planes:
        if (P&avail).bit_count()<4:
            continue
        inc = tuple(i for i,L in enumerate(lines) if L&P==L)
        if any(P&avail&~lines[i]==0 for i in inc):
            continue
        ps.append(((P&E).bit_count(),P>>off,inc))
    def profile(B):
        n = E.bit_count()+B.bit_count()
        sizes = [a+(b&B).bit_count() for a,b in ls]
        ordinary = comb(n,3)-sum(comb(l,3) for l in sizes)
        f = Counter()
        for a,b,inc in ps:
            p = a+(b&B).bit_count()
            if p<4:
                continue
            inside = [sizes[i] for i in inc if sizes[i]>=3]
            if p in inside:
                continue
            ordinary -= comb(p,3)-sum(comb(l,3) for l in inside)
            f[2,p] += comb(p,2)-sum(comb(l,2) for l in inside)
            for l in inside:
                f[l,p] += 1
        assert ordinary>=0
        f[2,3] += 3*ordinary
        return gamma(n,tuple(sorted((k,v) for k,v in f.items() if v)))
    return profile

# Independent certificate on actual dual flats, without incidence weights.
def direct(q,cols):
    n = len(cols)
    _,V,D = arithmetic(n)
    r = bytearray(1<<n)
    for U in range(1,1<<n):
        if U.bit_count()>4:
            r[U] = max(r[U^(1<<i)] for i in bits(U))
        else:
            basis = {}
            for i in bits(U):
                v = list(cols[i])
                for j in range(4):
                    if v[j]%q:
                        if j not in basis:
                            inv = pow(v[j]%q,-1,q)
                            basis[j] = [t*inv%q for t in v]
                            break
                        c = v[j]%q
                        v = [(a-c*b)%q for a,b in zip(v,basis[j])]
            r[U] = len(basis)
    h = {0:1}
    for U in range(1,1<<n):
        if any(r[U^(1<<i)]<r[U] for i in bits(U)):
            continue
        v = U.bit_count()-r[U]
        sums = [0]*(v+1)
        W = (U-1)&U
        while W:
            if W in h:
                sums[v-W.bit_count()+r[W]] += h[W]
            W = (W-1)&U
        sums[v] += 1
        h[U] = V[v]-sum(d*z for d,z in zip(D,sums))
    return len(h),unpack(n,h[(1<<n)-1])

def diff(a,b):
    return tuple(x-y for x,y in zip(a,b))

def run():
    totals = Counter()
    weakest = {}
    for q in (5,7,11):
        s = q+1
        nonsq = next(d for d in range(2,q) if pow(d,(q-1)//2,q)==q-1)
        matrices = dict(scalar=(2,0,0,2),split=(2,0,0,3),
                        Jordan=(2,1,0,2),irreducible=(0,nonsq,1,0))
        for tag,A in matrices.items():
            pts,long,planes = geometry(q,A)
            rng = Random(7300+q)
            before = totals.copy()
            for k in range(3,s+1):
                T = (0,1,q)
                U = (2,3,4)
                start = T+tuple(t for t in range(s) if t not in T)
                exts = {(T,T,tuple(sorted(start[:k]))),
                        (T,U,tuple(sorted(start[:k]))),
                        (T,T,tuple(sorted(start[::-1][:k])))}
                for rep in range(5):
                    exts.add(tuple(tuple(sorted(rng.sample(range(s),a))) for a in (3,3,k)))
                for ext in sorted(exts):
                    H = profiler(q,ext,long,planes)
                    totals['exteriors'] += 1
                    for m in range(3,s+1):
                        n = 6+k+m
                        B = (1<<m)-1
                        base = H(B)
                        if q==5 and k==3 and m==3 and ext==(T,T,T):
                            ids = [s*j+i for j,S in enumerate(ext+(tuple(bits(B)),)) for i in S]
                            nf,g = direct(q,[pts[i] for i in ids])
                            assert base==g
                            print("actual-flat control",q,tag,ext,tuple(bits(B)),nf,g,flush=True)
                        w = [(0,)*len(base) for _ in range(s)]
                        if m<s:
                            for j in range(m,s):
                                w[j] = diff(H(B^1^(1<<j)),base)
                            for i in range(1,m):
                                w[i] = diff(w[m],diff(H(B^(1<<i)^(1<<m)),base))
                        intercept = tuple(v-sum(w[j][i] for j in range(m))
                                          for i,v in enumerate(base))
                        test = tuple(rng.sample(range(s),m))
                        assert H(mask(test)) == tuple(v+sum(w[j][i] for j in test)
                                                     for i,v in enumerate(intercept))
                        totals['fixed_m'] += 1
                        totals['fourth_subsets'] += comb(s,m)
                        cuts,uniform = separators(n)
                        for i,c in enumerate(cuts):
                            sign = (-1)**i
                            order = sorted((sign*value(v,c),j) for j,v in enumerate(w))
                            chosen = tuple(sorted(j for _,j in order[:m]))
                            z = sign*value(intercept,c)+sum(a for a,_ in order[:m])
                            ratio = Fraction(z,uniform[i])
                            totals['cut_minima'] += 1
                            if tag not in weakest or ratio<weakest[tag][0]:
                                actual = H(mask(chosen))
                                assert sign*value(actual,c)==z
                                weakest[tag] = ratio,(q,A,ext,chosen,n,c,actual)
                            if z<=0:
                                actual = H(mask(chosen))
                                assert sign*value(actual,c)==z
                                print("SEPARATOR LOSS, not a counterexample:",q,A,ext,chosen,c,actual)
                                if n<=16:
                                    ids = [j*s+t for j,S in enumerate(ext+(chosen,)) for t in S]
                                    nf,g = direct(q,[pts[t] for t in ids])
                                    assert actual==g
                                    import sympy as sp
                                    x = sp.Symbol("x")
                                    d = n-5
                                    f = sp.Poly(sum(v*x**j*(1+x)**(d-2*j) for j,v in enumerate(g)),x)
                                    h = f.sqf_part()
                                    print("actual flats, H*, square-free degree, nonpositive roots:",
                                          nf,f.all_coeffs(),h.degree(),h.count_roots(-sp.oo,0))
                                return
            print("finished",q,tag,dict(totals-before),flush=True)
    print("TOTAL",dict(totals))
    for tag,(ratio,data) in weakest.items():
        print("weakest/uniform",tag,str(ratio),data)
run()
```
