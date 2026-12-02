```python
from functools import cache
from math import comb, factorial
from collections import Counter
import sympy as sp

# Include m=1 (U(2,2)). Independently compute the bottom row B=A^{-1}
# from BA=I, counting subflats of a fixed upper flat; then H*=BT.
line_rank = (0,1,1,2)  # empty, distinguished point a, other atom, whole line
def rk(F):
    i,k,b,e = F
    return line_rank[i]+k+e

flats = sorted(((i,k,b,e) for i in range(4) for k in range(8)
                for b in (0,1) if b <= k <= 6+b
                for e in (0,1) if not e or (i in (0,2) and not b)), key=rk)
assert flats[0] == (0,0,0,0) and flats[-1] == (3,7,1,0)

@cache
def gauss(n,k,q):
    if not 0 <= k <= n:
        return 0
    if k == 0 or k == n:
        return 1
    return gauss(n-1,k-1,q) + q**k*gauss(n-1,k,q)

@cache
def lower_rows(q):
    rows = []
    for h,U in enumerate(flats):
        j,l,c,f = U
        row = []
        for v,F in enumerate(flats[:h]):
            i,k,b,e = F
            d = rk(U)-rk(F)
            if d <= 0 or k > l or not (i == j or i == 0 or j == 3):
                continue
            all_labels = not f and j in (1,3) and c
            if e and not (f or all_labels):
                continue
            through = gauss(l-1,k-1,q) if c else 0
            n = through if b else gauss(l,k,q)-through
            if n:
                row.append((v,d,n, i == 2 and j == 3, bool(e and all_labels)))
        rows.append(row)
    return rows

def gamma(m,q,t):
    B = [[1]]
    rows = lower_rows(q)
    for U,row in zip(flats[1:], rows[1:]):
        p = [0]*(1+rk(U))
        for v,d,n,mm,tt in row:
            w = -(-1)**d * n * (m if mm else 1) * (t if tt else 1)
            for k,b in enumerate(B[v]):
                h = w*b
                for l in range(k,k+d+1):
                    p[l] += h
        B.append(p)
    H = B[-1].copy()
    for v,d,n,mm,tt in rows[-1]:
        w = (-1)**d * n * (m if mm else 1) * (t if tt else 1)
        for k,b in enumerate(B[v]):
            H[k+d] += w*b
    assert H.pop() == 0 and H == H[::-1]
    g = []
    for k in range(5):
        h = H[k]
        g.append(h)
        for l in range(9-2*k):
            H[k+l] -= comb(8-2*k,l)*h
    assert not any(H) and g[0] == m*(t+1)*q**21
    return tuple(g)

def disc(g):
    e,d,c,b,a = g
    I = 12*a*e-3*b*d+c*c
    J = 72*a*c*e+9*b*c*d-27*a*d*d-27*b*b*e-2*c**3
    D,r = divmod(4*I**3-J**2,27)
    assert r == 0
    return D

def interp(values):
    a = list(values)
    newton = []
    while a:
        c,r = divmod(a[0],factorial(len(newton)))
        assert r == 0
        newton.append(c)
        a = [y-x for x,y in zip(a,a[1:])]
    p = [newton.pop()]
    for k in reversed(range(len(newton))):
        p = [newton[k]-k*p[0]] + [x-k*y for x,y in zip(p,p[1:])] + [p[-1]]
    return p

def sample_corners(q):
    return [gamma(m,q,t) for m,t in ((1,0),(2,0),(1,1),(2,1))]

def bilinear(corners,u,t):
    return tuple(a+u*(b-a)+t*(c-a)+u*t*(d-b-c+a) for a,b,c,d in zip(*corners))

def stats(coeff):
    nz = {k:a for k,a in coeff.items() if a}
    return (tuple(max(k[i] for k in nz) for i in range(3)),
            sum(a>0 for a in nz.values()), sum(a<0 for a in nz.values()),
            nz[0,0,0], min(nz.values()))

samples = [sample_corners(2+s) for s in range(127)]
assert samples[0][1] == (4194304,196387840,1194104416,1281099816,129198240)
assert bilinear(samples[25],10,19) == gamma(11,27,19)
print("m=1,q=2: G0 and G1-G0", samples[0][0],
      tuple(y-x for x,y in zip(samples[0][0],samples[0][2])),flush=True)

# Degree bounds in (u=m-1,s=q-2,t) are (1,21,1) for gamma and
# (6,126,6) for the discriminant. Convert the full grids to ordinary monomials.
def coefficient_box(grid,nu,ns,nt):
    S = {(u,t):interp([grid[u,s,t] for s in range(ns)]) for u in range(nu) for t in range(nt)}
    U = {(s,t):interp([S[u,t][s] for u in range(nu)]) for s in range(ns) for t in range(nt)}
    return {(u,s,t):a for u in range(nu) for s in range(ns)
            for t,a in enumerate(interp([U[s,j][u] for j in range(nt)]))}

Ds = {(u,s,t):disc(bilinear(c,u,t)) for s,c in enumerate(samples) for u in range(7) for t in range(7)}
D = coefficient_box(Ds,7,127,7)
L = coefficient_box({(u,s,t):bilinear(samples[s],u,t)[4] for s in range(22)
                     for u in range(2) for t in range(2)},2,22,2)
print("stats = (degrees u,s,t; positive; negative; constant; least nonzero)",flush=True)
for name,P in [('disc',D),('LC',L)]:
    print(name,stats(P),flush=True)
    boundary = {k:a for k,a in P.items() if k[0] == 0}
    print(name,"m=1 slice",stats(boundary),flush=True)
assert sum(a*12**u*129**s*8**t for (u,s,t),a in D.items()) == disc(gamma(13,131,8))

z = sp.symbols("z")
base = sp.Poly.from_list(list(reversed(samples[0][0])),z)
assert base.discriminant() == D[0,0,0]
chain = base.sqf_part().sturm()
def var(seq):
    seq = [sp.sign(r) for r in seq if r]
    return sum(a != b for a,b in zip(seq,seq[1:]))
print("m=1,q=2,t=0 Sturm:",base.sqf_part().degree(),
      var([(-1)**p.degree()*p.LC() for p in chain]),var([p.TC() for p in chain]),flush=True)
```
