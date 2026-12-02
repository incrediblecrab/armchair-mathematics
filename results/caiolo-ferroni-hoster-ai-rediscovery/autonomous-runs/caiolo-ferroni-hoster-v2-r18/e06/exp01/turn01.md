```python
from math import comb, gcd
from functools import cache
from fractions import Fraction
from itertools import product
from collections import Counter
import sympy as sp

@cache
def Q(q, a, b):
    if b < 0 or b > a:
        return 0
    if b == 0 or b == a:
        return 1
    return Q(q,a-1,b-1) + q**b * Q(q,a-1,b)

def conv(p, f):
    v = [0]*(len(p)+len(f)-1)
    for i,c in enumerate(p):
        for j,h in enumerate(f):
            v[i+j] += c*h
    return v

@cache
def ordinary_interval(q,a,aug):
    # F=T^{-1} or H=F Z(-x) on a subspace interval; q=1 gives Boolean.
    if not a:
        return (1,)
    p = [0]*(a+int(aug))
    for j in range(a):
        s = (-1)**(a-j+1)*Q(q,a,j)
        f = conv(ordinary_interval(q,j,True), [1]*(a-j+int(aug)))
        for i,c in enumerate(f):
            p[i] += s*c
    return tuple(p)

def gamma(p):
    p = list(p)
    n = len(p)-1
    g = []
    for i in range(n//2+1):
        c = p[i]
        g.append(c)
        for j in range(n-2*i+1):
            p[i+j] -= c*comb(n-2*i,j)
    assert not any(p)
    return g

@cache
def template(d,q,k):
    r = d+k
    z = (r-1)//2+1
    W = [[[0]*z for j in range(r)] for a in range(d+1)]
    for a in range(1,d+1):
        for j in range(a+k):
            p = a+k-j
            f = conv(ordinary_interval(1,j,True), [1]*(p+int(a<d)))
            if a<d:
                f = conv(f,ordinary_interval(q,d-a,False))
            u = [(-1)**(p+1)*c for c in gamma(f)]
            for i,c in enumerate(u):
                W[a][j][i] += c
            # Remove j-subsets whose old span has dimension <= j-k.
            # Partial sum of Gaussian Mobius coefficients below that cutoff.
            for b in range(j-k+1):
                h = j-k-b
                s = Q(q,d-b,a-b)*(-1)**h*q**(h*(h+1)//2)*Q(q,a-b-1,h)
                for i,c in enumerate(u):
                    W[b][j][i] -= s*c
    types = []
    for a in range(1,d+1):
        L = (q**a-1)//(q-1)
        if a==d:
            types.append((a,d+1,L,1))
            continue
        total = 0
        for h in range(a+1):
            N = comb(d+1,h)*sum((-1)**i*comb(d+1-h,i)*Q(q,d-h-i,a-h-i)
                                for i in range(a-h+1))
            assert N>=0
            if N:
                types.append((a,h,L,N))
            total += N
        assert total==Q(q,d,a)
    return W,types

def calc(d,q,k,m,n):
    r = d+k
    W,types = template(d,q,k)
    if (d+1)*m + ((q**d-1)//(q-1)-d-1)*n < r:
        return None
    g = [0]*((r-1)//2+1)
    for a,h,L,N in types:
        e = h*m+(L-h)*n
        if e<a+k:
            continue
        b = 1
        for j,v in enumerate(W[a]):
            if j>e:
                break
            c = N*b
            for i,x in enumerate(v):
                g[i] += c*x
            b = b*(e-j)//(j+1)
    return tuple(g)

# Direct independent check: no subspace types, Gaussian inversion, or T.
# Enumerate flats by the given rank oracle, rank-selected flags, and Thm 4.9.
def direct_binary(d,k,m,n):
    marked = {1<<i for i in range(d)} | {(1<<d)-1}
    cols = [v for v in range(1,1<<d) for _ in range(m if v in marked else n)]
    E = (1<<len(cols))-1
    R = []
    for X in range(E+1):
        basis = [0]*d
        for i,v in enumerate(cols):
            if X>>i&1:
                while v:
                    b = v.bit_length()-1
                    if not basis[b]:
                        basis[b] = v
                        break
                    v ^= basis[b]
        R.append(min(X.bit_count(),k+sum(bool(v) for v in basis)))
    flats = [X for X in range(E+1)
             if all(R[X|1<<i]>R[X] for i in range(len(cols)) if not (X>>i&1))]
    r = R[E]
    prev = {Y:[X for X in flats if X!=Y and (X&Y)==X] for Y in flats}
    @cache
    def flags(Y,S):
        if not S:
            return 1
        j = S.bit_length()
        return sum(flags(X,S^(1<<(j-1))) for X in prev[Y] if R[X]==j)
    h = [flags(E,S) for S in range(1<<(r-1))]
    for j in range(r-1):
        for S in range(len(h)):
            if S>>j&1:
                h[S] -= h[S^(1<<j)]
    g = [0]*((r-1)//2+1)
    for S in range(1<<(r-2)):
        if not (S&(S<<1)):
            g[S.bit_count()] += h[len(h)-1-S]
    return len(flats),tuple(g)

for par in [(3,2,3,1,1),(3,2,3,1,2),(3,2,3,2,1)]:
    d,q,k,m,n = par
    nf,g = direct_binary(d,k,m,n)
    assert g==calc(*par), (par,g,calc(*par))
    print("labeled-flat check",par,nf,g,flush=True)

def prim(a):
    while a and not a[-1]:
        a.pop()
    if not a:
        return []
    c = gcd(*a)
    return [v//c for v in a]

def variations(v):
    v = [x>0 for x in v if x]
    return sum(a!=b for a,b in zip(v,v[1:]))

def stcert(g):
    a = prim(list(g))
    b = prim([i*a[i] for i in range(1,len(a))])
    S = [a]
    while b:
        S.append(b)
        while a and len(a)>=len(b):
            shift = len(a)-len(b)
            c = a[-1]*(1 if b[-1]>0 else -1)
            a = [v*abs(b[-1]) for v in a]
            for i,x in enumerate(b):
                a[shift+i] -= c*x
            a = prim(a)
        a,b = b,[-v for v in a]
    if len(S[-1])>1:
        t = sp.Symbol("t")
        P = sp.Poly.from_list(list(reversed(g)),t,domain=sp.ZZ)
        return tuple((f.degree(),e,*stcert(tuple(map(int,reversed(f.all_coeffs()))))[0][2:])
                     for f,e in P.sqf_list()[1])
    return ((len(g)-1,1,variations([(-1)**(len(p)-1)*p[-1] for p in S]),
             variations([p[0] for p in S])),)

def fullpoly(g,r):
    return tuple(sum(c*comb(r-1-2*i,j-i) for i,c in enumerate(g)
                     if i<=j<=r-1-i) for j in range(r))

def sweep():
    for r in range(6,17):
        signatures = Counter()
        minD = closest = None
        if r==6:
            qs = (2,3,4,5,7,8,11,16,31,127,1024)
            weights = list(product((1,2,3,4,5,7,16,64,1024),repeat=2))
        else:
            qs = (2,3,7,31)
            weights = [(1,1),(1,2),(2,1),(1,64),(64,1),(1,10000),
                       (10000,1),(2,17),(17,2),(4,4)]
        for d in range(2,r):
            for q in qs:
                for m,n in weights:
                    par = d,q,r-d,m,n
                    g = calc(*par)
                    if g is None:
                        continue
                    assert min(g)>0
                    if r==6:
                        A,B,C = g
                        D = B*B-4*A*C
                        datum = D,par,g
                        minD = datum if minD is None else min(minD,datum)
                        datum = Fraction(D,B*B),par,g
                        closest = datum if closest is None else min(closest,datum)
                        bad = D<0
                        signatures["D positive" if D>0 else "D zero" if not D else "D negative"] += 1
                    else:
                        cert = stcert(g)
                        signatures[cert] += 1
                        bad = sum(e*(v-w) for _,e,v,w in cert)!=len(g)-1
                    if bad:
                        print("FAILURE",par,"gamma",g,"H ascending",fullpoly(g,r),
                              "squarefree/Sturm",stcert(g),flush=True)
                        return
        print("rank",r,"counts",dict(signatures),flush=True)
        if r==6:
            print("minimum D",minD,"minimum D/B^2",closest,flush=True)

sweep()
```
