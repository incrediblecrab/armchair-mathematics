```python
from math import comb
from fractions import Fraction
import sympy as sp

B = 18
x = sp.Symbol("x")
r = sp.Symbol("r")

def lower(a, b):
    return b == 0 or a > b

def lattice(states):
    index = {s: i for i, s in enumerate(states)}
    edges = []
    for j in range(len(states[0])):
        es = []
        for i, s in enumerate(states):
            prev = s[:j] + (s[j] - 1,) + s[j+1:]
            if prev in index:
                es.append((index[prev], i))
        edges.append(es)
    return index, edges

def zeta(vec, edges, reverse=False):
    a = vec.copy()
    if reverse:
        for es in reversed(edges):
            for i, j in reversed(es):
                a[i] += a[j]
    else:
        for es in edges:
            for i, j in es:
                a[j] += a[i]
    return a

# pre[p][M] counts strict chains of p nonempty levels ending at any I <= M.
states = [(a, v, w) for a in range(B+1) for v in range(a+1)
          if lower(a,v) for w in range(v+1) if lower(v,w)]
idx, edges = lattice(states)
vec = [int(s == (0,0,0)) for s in states]
pre = []
for p in range(max(map(sum, states))+1):
    a = zeta(vec, edges)
    pre.append(a)
    vec = [u-v for u,v in zip(a,vec)]

def density(b, c):
    m = 2*b+1+c
    # J is the ideal after the level containing the marked top-right cell.
    # M is the largest subideal of J avoiding that cell.
    js = [(v,w) for v in range(b+1) for w in range(min(c,v)+1) if lower(v,w)]
    _, e = lattice(js)
    M = [idx[b,min(v,b-1),w] for v,w in js]
    post = [int(s == (b,c)) for s in js]
    H = [0]*m
    for q in range(b+c+1):
        for p in range(min(len(pre),m-q)):
            A = sum(post[i]*pre[p][M[i]] for i in range(len(js)) if post[i])
            if not A:
                continue
            # A counts surjections onto p+1+q levels with mark at level p+1.
            u = (-1)**(p+q)*comb(p+q,p)*A
            for j in range(p+1):
                H[q+j] += (-1)**j*comb(p,j)*u
        a = zeta(post,e,True)
        post = [u-v for u,v in zip(a,post)]
    return H

def times_linear(a, shift):
    return [u+v*shift for u,v in zip([0]+a,a+[0])]

def numerator(H):
    # Delta(r) = integral_0^1 x^(r-1) (1-x) H(x) dx.
    # Positive common denominator prod_{j=0}^m(r+j); expand at r=2.
    residues = [u-v for u,v in zip(H+[0],[0]+H)]
    den, num = [1], [0]
    for j, v in enumerate(residues):
        a = times_linear(num,j+2)
        for i, d in enumerate(den):
            a[i] += v*d
        num, den = a, times_linear(den,j+2)
    while len(num)>1 and num[-1]==0:
        num.pop()
    return num, residues

def poly(a,z):
    return sp.Poly.from_list(a[::-1], z, domain=sp.ZZ)

def run():
    certified = isolated = positive_density = 0
    for b in range(3,B+1):
        for c in range(1,b-1):
            H = density(b,c)
            n, R = numerator(H)
            m = len(H)
            def delta(k):
                return sum(Fraction(v,k+j) for j,v in enumerate(R))
            assert Fraction(n[0],sp.prod(2+j for j in range(m+1))) == delta(2)
            if b <= 4:
                print("sample", (b,c), "H =", sp.factor(poly(H,x).as_expr()),
                      "Delta =", sp.factor(poly(n,r).shift(-2).as_expr() /
                                          sp.prod(r+j for j in range(m+1))),
                      "Delta(2) =", delta(2), flush=True)
            # Descartes after x=y/(1+y) tests positivity of the density on (0,1).
            d = m-1
            if all(sum(H[j]*comb(d-j,i-j) for j in range(i+1)) >= 0
                   for i in range(d+1)) and any(H):
                positive_density += 1
            if n[0]>0 and all(v>=0 for v in n):
                certified += 1
                continue
            P = poly(n,x)
            roots = P.intervals(inf=0,eps=sp.Rational(1,8))
            isolated += 1
            candidates = {2}
            for ((l,h),mult) in roots:
                candidates.update(range(max(2,2+int(l)-1),2+int(h)+3))
            for k in sorted(candidates):
                if delta(k)<0:
                    print("NEGATIVE", (b,c,k), "lambda", (b+k+1,b+1,b,c),
                          "mu", (b+1,), "coefficient", delta(k),
                          "residues", R, "root intervals in r-2", roots, flush=True)
                    return
            print("root isolation", (b,c), roots, flush=True)
        if b in (6,10,14,B):
            print("through b =", b, "Descartes-certified =", certified,
                  "isolated separately =", isolated,
                  "nonnegative density certificates =", positive_density, flush=True)
run()
```
