```python
import sympy as s
from functools import reduce
from itertools import product
from math import gcd, factorial
from collections import Counter

# Test the preservation obstruction with the star normalization imposed.
# S=Y+Z, P=YZ. A quadratic G=aX^2+bXS+S^2+cP is monic in Y.
# In (X,S,Y-Z) its two quadratic blocks are
# [[a,b/2],[b/2,1+c/4]] and [-c/4]. Thus c>=0, b^2>=a*(4+c)
# give at most one positive eigenvalue; positivity on the orthant gives stability.
# Every input is a product of such forms and monic positive linear forms.
# For even prefixes also impose [X^n]Q=0; for odd ones require [X^n]Q>0.

def primitive(a):
    while a and not a[-1]:
        a.pop()
    if not a:
        return []
    g = reduce(gcd,a,0)
    return [v//g for v in a]

def real_count(h):
    a = primitive(h[:])
    b = primitive([i*a[i] for i in range(1,len(a))])
    degree = len(a)-1
    signs = []
    while a:
        signs.append((a[-1]*(-1)**(len(a)-1),a[-1]))
        if not b:
            break
        r = a[:]
        while len(r)>=len(b):
            k = len(r)-len(b)
            g = gcd(r[-1],b[-1])
            v = r[-1]*(1 if b[-1]>0 else -1)//g
            u = abs(b[-1])//g
            r = [u*j for j in r]
            for i,j in enumerate(b):
                r[k+i] -= v*j
            r = primitive(r)
        a,b = b,[-j for j in r]
    def var(L):
        return sum((i>0)!=(j>0) for i,j in zip(L,L[1:]))
    return degree-len(a)+1,*(var(L) for L in zip(*signs))

def jet(f,x,y,z):
    S,P = y+z,y*z
    if len(f)==1:
        a, = f
        return a*x+S,a+2,0,a*P+x*S
    a,b,c = f
    v = a*x*x+b*x*S+S*S+c*P
    vx = 2*a*x+b*S
    vy = b*x+2*S+c*z
    vz = b*x+2*S+c*y
    return v,vx+vy+vz,2*(a+2*b+4+c),P*vx+x*(z*vy+y*vz)

def residual(factors,odd,v):
    # Evaluate at X=denominator, Z=numerator, and interpolate in Y.
    # Return (T_pair Q)*(product of distinct factors)^2/Q.
    z,x = int(v.p),int(v.q)
    degree = 1+2*sum(1 if len(f)==1 else 2 for f,m in factors)
    vals = []
    for y in range(degree+1):
        H,K = x*(y+z)+y*z,x*y*z
        V,C = ((3*x+y+z,2*x*(y+z)) if odd else (y+z,2*y*z))
        L,B,E,W = 1,0,0,0
        for f,m in factors:
            g,d,dd,w = jet(f,x,y,z)
            E = E*g*g+2*B*g*m*d*L + L*L*(m*(m-1)*d*d + m*g*dd)
            B,W,L = B*g+L*m*d,W*g+L*m*w,L*g
        vals.append(V*L*L+L*((2*H+C)*B-W)+2*K*E)
    coeff = []
    for k in range(degree+1):
        a,b = divmod(vals[0],factorial(k))
        assert not b
        coeff.append(a)
        vals = [j-i for i,j in zip(vals,vals[1:])]
    h = [coeff[-1]]
    for k in range(degree-1,-1,-1):
        h = [coeff[k]-k*h[0]]+[h[j-1]-k*h[j] for j in range(1,len(h))]+[h[-1]]
    return primitive(h)

def ratlist(values):
    return tuple(dict.fromkeys(s.Rational(v) for v in values))

zs = ratlist(["-1/7",-31,"-1/2",-1,-2,-4,"-1/4","-1/8","-1/16",
              "-3/2","-3/8","-3/16",-8,-16,1,"1/4",4])
params = [(0,b,c) for b in (1,4,16) for c in (0,4,32,256)]
params += [(a,b,c) for a,b in [(1,2),(1,4),(1,8),(1,16),(4,16),(16,16),(64,64),(256,256)]
           for c in sorted({0,b*b//a-4,max(0,b*b//(2*a)-4)})
           if c>=0 and b*b>=a*(4+c)]
forms = sorted(set(params))
pool = {0:set(),1:set()}
for f in forms:
    for m in (1,2,3,5,10,20):
        for other in ((),(((0,),1),),(((0,),2),),(((1,),1),),(((4,),2),)):
            fs = tuple(sorted(((f,m),)+other))
            odd = int(f[0]>0 and all(g[0]>0 for g,k in other))
            pool[odd].add(fs)

# Approximate the asymmetric-scale, two-quadratic odd obstruction as well.
near = [(1,8,60),(1,16,252),(16,16,12),(64,64,60),(256,256,252),(1,2,0)]
for f,g in product(near,repeat=2):
    if f<g:
        for i,j in [(1,1),(1,2),(2,2),(3,3),(5,5),(10,10),(20,20),(30,30)]:
            pool[1].add(((f,i),(g,j)))

X,Y,Z,t = s.symbols("X Y Z t")
D = lambda h: sum(s.diff(h,v) for v in (X,Y,Z))
def form(f):
    if len(f)==1:
        return f[0]*X+Y+Z
    a,b,c = f
    return a*X**2+b*X*(Y+Z)+(Y+Z)**2+c*Y*Z

def certificate(fs,odd,v):
    # Independent direct symbolic action, cancelling only known real-rooted factors.
    S,H,K = Y+Z,X*(Y+Z)+Y*Z,X*Y*Z
    V,C = ((3*X+S,2*X*S) if odd else (S,2*Y*Z))
    q = s.prod(form(f)**m for f,m in fs)
    h = V*q+(2*H+C)*D(q) - sum(w*s.diff(q,k) for k,w in
                                 [(X,Y*Z),(Y,X*Z),(Z,X*Y)])+2*K*D(D(q))
    p = s.Poly(h.subs({X:1,Y:t,Z:v}),t)
    g = p.sqf_part()
    seq = g.to_field().sturm()
    signs = [1 if f.LC()>0 else -1 for f in seq]
    def var(L):
        return sum(a!=b for a,b in zip(L,L[1:]))
    lo = var([a*(-1)**f.degree() for a,f in zip(signs,seq)])
    hi = var(signs)
    print("normalized non-tree obstruction: parity",odd,"factors",fs,"z",v,
          "pencil degree",p.degree(),"square-free factorization",
          s.factor_list(g.as_expr()),"square-free degree, variations",g.degree(),lo,hi,flush=True)
    assert lo-hi<g.degree() and q.subs({X:0,Y:1,Z:0})==1

for odd in (0,1):
    seen = 0
    for fs in sorted(pool[odd],key=lambda fs:(sum((1 if len(f)==1 else 2)*m for f,m in fs),
                                               max(max(f) for f,m in fs),fs)):
        hit = None
        for v in zs:
            h = residual(fs,odd,v)
            if not h:
                continue
            d,lo,hi = real_count(h)
            seen += 1
            if lo-hi<d:
                hit = v
                break
        if hit is not None:
            certificate(fs,odd,hit)
            break
    print("parity",odd,"exact pencil samples",seen,"hit",hit is not None,flush=True)
```
