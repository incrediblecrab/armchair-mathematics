```python
from math import comb, prod
from fractions import Fraction
import numpy as np
import sympy as sp

def marked_counts(lam, mu):
    lo = mu + (0,) * (len(lam) - len(mu))
    n = sum(lam) - sum(lo)
    assert lo[0] < lam[0]
    states = []
    def visit(p):
        r = len(p)
        if r == len(lam):
            states.append(p)
            return
        hi = lam[r] if not p else min(lam[r], max(0, p[-1] - 1))
        for v in range(lo[r], hi + 1):
            visit(p + (v,))
    visit(())
    ix = {p: k for k, p in enumerate(states)}
    edges = {}
    for k, p in enumerate(states):
        for r, v in enumerate(p):
            if v < lam[r] and (r == 0 or v + 1 < p[r-1]):
                q = p[:r] + (v+1,) + p[r+1:]
                s, d = edges.setdefault((r, v+1), ([], []))
                s.append(k)
                d.append(ix[q])
    # Each comparable pair is joined by exactly one path adding cells
    # in row-major order, including the empty path for equality.
    fw = [(np.array(s), np.array(d)) for _, (s,d) in sorted(edges.items())]
    bw = [(d,s) for s,d in reversed(fw)]
    def zeta(x, ops):
        y = x.copy()
        for s,d in ops:
            y[d] += y[s]
        return y
    mark = np.array([p[0] == lam[0] for p in states])
    suffix = []
    y = np.zeros(len(states), dtype=object)
    y[ix[lam]] = 1
    while y.any():
        suffix.append(y[mark])
        y = zeta(y, bw) - y
        y[~mark] = 0
    x = np.zeros(len(states), dtype=object)
    x[ix[lo]] = 1
    b = {}
    i = 0
    while x.any():
        w = zeta(x, fw)
        crossing = w[mark]
        for j, tail in enumerate(suffix[:n-i]):
            v = int(crossing @ tail)
            if v:
                b[i,j] = v
        x = w - x
        x[mark] = 0
        i += 1
    assert b[0,0] == 1
    assert b.get((1,0),0) + b.get((0,1),0) == len(states)-2
    return n, len(states), b

def residues(n,b):
    # Partial fractions of the consecutive-factor denominators.
    R = [0]*(n+1)
    for (i,j), v in b.items():
        w = (-1)**(i+j) * comb(i+j,j) * v
        for h in range(i+1):
            R[j+1+h] += (-1)**h * comb(i,h) * w
    return R

a = sp.Symbol("a")
def numerator(R):
    poles = [k for k,r in enumerate(R) if r]
    D = [1]
    for k in poles:
        D = [u+k*v for u,v in zip([0]+D, D+[0])]
    P = [0]*len(poles)
    for k in poles:
        q = 0
        for h in range(len(poles)-1,-1,-1):
            q = D[h+1] - k*q
            P[h] += R[k]*q
        assert D[0] == k*q
    return sp.Poly.from_list(P[::-1] or [0], a, domain=sp.ZZ), poles

def sign_test(P):
    if P.is_zero:
        return "zero", None
    if P.eval(0)>0 and all(c>=0 for c in P.all_coeffs()):
        return "positive (Descartes: zero sign changes)", None
    intervals = P.intervals(inf=0, eps=sp.Rational(1,4))
    probes = {0,1}
    for (l,r), mult in intervals:
        for x in range(max(0,int(sp.floor(l))-1),int(sp.ceiling(r))+2):
            probes.add(x)
    bad = next((x for x in sorted(probes) if P.eval(x)<0),None)
    return ("isolated nonnegative roots: "+str(intervals)), bad

def test(lam,mu):
    n, ideals, b = marked_counts(lam,mu)
    R = residues(n,b)
    val = lambda x: sum(Fraction(r,x+k) for k,r in enumerate(R) if r)
    direct0 = sum(Fraction((-1)**(i+j)*v,i+j+1) for (i,j),v in b.items())
    assert val(0) == direct0
    P, poles = numerator(R)
    for x in (0,1,10):
        assert val(x) == Fraction(int(P.eval(x)),prod(x+k for k in poles))
    sign, bad = sign_test(P)
    diff = [u-v for u,v in zip(R+[0],[0]+R)]
    monotone, up = sign_test(numerator(diff)[0])
    print("BASE",lam,mu,"cells",n,"ideals",ideals,"marked pairs",len(b),flush=True)
    print("L(0), L(1), L(10):",*(val(x) for x in (0,1,10)),flush=True)
    print("poles",poles,"degree",P.degree(),"leading",P.LC(),
          "sign",sign,"negative integer",bad,flush=True)
    print("L(a)-L(a+1):",monotone,"negative integer",up,flush=True)
    if bad is not None:
        print("HIT", (lam[0]+bad,)+lam[1:],mu,bad,val(bad),flush=True)
    if P.degree() <= 12:
        print("numerator:",sp.factor(P.as_expr()),flush=True)
    return bad

seed = (13,12,11,10,9,8,7,6,5,3,1)
cases = [(seed,(4,2)), (seed,(5,3,1)), (seed,(6,4,2)),
         ((14,13,12,11,10,9,8,7,6,5,3,1),(4,2)),
         ((13,12,11,10,9,8,7,6,4,2),(4,2)),
         ((9,7,5,3,1),(6,4,2)),
         ((13,11,9,7,5,3,1),(10,8,6,4,2))]
for lam,mu in cases:
    if test(lam,mu) is not None:
        break
```
