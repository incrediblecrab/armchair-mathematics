```python
from functools import cache
from fractions import Fraction
from itertools import product as cartesian
from math import comb, gcd
import numpy as np
import sympy as sp

def C(n, k):
    return comb(n, k) if 0 <= k <= n else 0

def add(v, p, a):
    for i, t in enumerate(p):
        v[i] += a*t

@cache
def band(p, gap, aug):
    width = gap + int(aug)
    s = (-1)**(gap+1)
    return tuple(s*sum(p[max(0,i-width+1):i+1]) for i in range(len(p)+width-1))

@cache
def boolean(k):
    if not k:
        return (1,)
    v = [0]*(k+1)
    for j in range(k):
        add(v, band(boolean(j), k-j, True), C(k,j))
    return tuple(v)

@cache
def productF(d,h,b):
    v = [0]*(d+b+1)
    for a in range(d):
        for j in range(b+1):
            add(v, band(boolean(a+j), d+b-a-j, True), C(h,a)*C(b,j))
    for j in range(b):
        add(v, band(productF(d,h,j), b-j, True), C(b,j))
    return tuple(v)

@cache
def gamma(p):
    assert p == p[::-1]
    w, g = list(p), []
    for i in range((len(p)+1)//2):
        a = w[i]
        g.append(a)
        for j in range(len(p)-2*i):
            w[i+j] -= a*C(len(p)-1-2*i,j)
    assert not any(w)
    return tuple(g)

def primitive(p):
    v = tuple(p)
    g = gcd(*v)
    return tuple(x//g for x in v) if g else ()

def newton(a, axis):
    a = np.swapaxes(a, 0, axis).copy()
    out = a.copy()
    for i in range(len(a)):
        out[i] = a[0]
        a = a[1:] - a[:-1]
    return np.swapaxes(out, 0, axis)

def ev(v, t):
    p,q = t.numerator,t.denominator
    a, f = v[-1], q
    for b in v[-2::-1]:
        a, f = f*b-p*a, f*q
    return a

grid = sorted({Fraction(j,16)*Fraction(2)**e for e in range(-24,10)
               for j in range(16,32)})

def common_cuts(anchor, strict, weak):
    m = len(anchor)-1
    trials = [[] for _ in range(m+1)]
    j, sign = 0, 1
    for t in grid:
        s = ev(anchor,t)
        if not s:
            continue
        if s*sign < 0:
            j, sign = j+1, -sign
        trials[j].append(t)
    assert j == m
    ans = []
    for j in range(1,m):
        sign = (-1)**j
        trials[j].sort(key=lambda t:(t.numerator.bit_length()+t.denominator.bit_length(),
                                     t.numerator+t.denominator))
        ans.append(next((str(t) for t in trials[j]
                         if all(sign*ev(v,t)>0 for v in strict)
                         and all(sign*ev(v,t)>=0 for v in weak)), None))
    return ans

# Independent defining-inverse computation on the two-disjoint-cap anchor.
def anchor_inverse():
    sizes, r = (7,9,1), 9
    def rk(s):
        a,b,c = s
        return min(r,a+b+c,4+b+c,6+a+c)
    flats = [s for s in cartesian(*(range(k+1) for k in sizes))
             if all(rk(s[:i]+(s[i]+1,)+s[i+1:])>rk(s)
                    for i in range(3) if s[i]<sizes[i])]
    @cache
    def interval(s,t):
        out = []
        for w in flats:
            if all(a<=b<=c for a,b,c in zip(s,w,t)):
                a,b,c = (C(k-i,j-i) for i,j,k in zip(s,w,t))
                out.append((w,a*b*c))
        return out
    @cache
    def mu(s,t):
        if s == t:
            return 1
        return -sum(c*mu(s,w) for w,c in interval(s,t) if w!=t)
    @cache
    def reduced(s,t):
        k = rk(t)-rk(s)
        a = [0]*(k+1)
        for w,c in interval(s,t):
            a[rk(w)-rk(s)] += (-1)**k*c*mu(s,w)
        assert sum(a)==0
        return tuple(-sum(a[:i+1]) for i in range(k))
    @cache
    def H(s):
        if s == sizes:
            return (1,)
        v = [0]*(r-rk(s))
        for w,c in interval(s,sizes):
            if w != s:
                for i,b in enumerate(reduced(s,w)):
                    for j,e in enumerate(H(w)):
                        v[i+j] += c*b*e
        return tuple(v)
    h = H((0,0,0))
    assert gamma(h) == (8106,2480907,42440475,97360794,18162921)
    x = sp.Symbol("x")
    f = sp.Poly.from_list(h[::-1], gens=x)
    st = f.sqf_part().sturm()
    def variations(signs):
        v = [sp.sign(s) for s in signs if s]
        return sum(a!=b for a,b in zip(v,v[1:]))
    print("defining inverse anchor: H ascending", h, "Sturm variations (-inf,0,+inf)",
          (variations([(-1)**s.degree()*s.LC() for s in st]),
           variations([s.eval(0) for s in st]),variations([s.LC() for s in st])),
          flush=True)

anchor_inverse()

for r in range(9,17):
    # Every (r-1)-set hits the threshold a>=d for at most one block.
    # N=C(n,r-1); W=# charged (r-1)-sets. At a fixed n the mixed G is
    # a convex combination of uniform U and the virtual vertices V/W,
    # V=W*U+N*(G_single-U), with weights count*W/N on these vertices.
    degree = 2*r-2
    K = max(degree,23)
    ix = np.arange(K+1)
    ij = ix[:,None]+ix[None,:]
    nlist = [r+1+s for s in range(2*K+1)]
    L = [gamma(band(boolean(k),r-k,False)) for k in range(r)]
    U = np.array([[sum(C(n,k)*L[k][j] for k in range(r))
                   for j in range(len(L[0]))] for n in nlist], dtype=object)
    UU = U[ij]
    N = np.array([C(n,r-1) for n in nlist], dtype=object)[ij]
    unew = newton(U[:r],0)
    strict = {primitive(U[0])}
    weak = {primitive(v) for v in unew}
    finite = {primitive(v) for v in U[7:24]}
    finite_mask = (ij>=7)&(ij<=23)
    for d in range(2,r):
        # A=h-d-1, B=o-(r-d) independently nonnegative, n=r+1+A+B.
        # Each gamma coefficient of V has total degree <=2r-2 in (A,B).
        W = np.zeros_like(N)
        D = np.zeros_like(UU)
        for b in range(r-d):
            ob = np.array([C(r-d+i,b) for i in range(K+1)],dtype=object)
            w, delta = [], []
            for i in range(K+1):
                h = d+1+i
                w.append(C(h,r-1-b))
                v = list(gamma(band(productF(d,h,b),r-d-b,False)))
                for a in range(d,r-b):
                    add(v,L[a+b],-C(h,a))
                delta.append(v)
            W += np.array(w,dtype=object)[:,None]*ob[None,:]
            D += np.array(delta,dtype=object)[:,None,:]*ob[None,:,None]
        V = W[:,:,None]*UU + N[:,:,None]*D
        finite.update(primitive(v) for v in V[finite_mask])
        strict.add(primitive(V[0,0]))
        coeff = newton(newton(V,0),1)
        assert not np.any(coeff[ij>degree])
        weak.update(primitive(v) for v in coeff[ij<=degree])
    weak.discard(())
    assert () not in strict
    def ordered(S):
        return sorted(S,key=lambda v:(sum(abs(x) for x in v),v))
    mid = tuple(U[15])
    fin = common_cuts(mid,ordered(finite),[]) if () not in finite else None
    inf = common_cuts(mid,ordered(strict),ordered(weak))
    print("rank",r,"single packing row, coranks 8..24:",fin,
          "all positive coranks, Newton cuts:",inf,
          "nonzero primitive Newton vectors:",len(weak),flush=True)
```
