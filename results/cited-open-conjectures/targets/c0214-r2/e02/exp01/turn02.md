```python
from fractions import Fraction
from functools import cache
from math import factorial
from time import monotonic
import numpy as np
import sympy as sp

L = sp.Symbol("L")

@cache
def basis(m):
    # Coefficients of D_m(L)/(L+j), in ascending order.
    d = [1]
    for j in range(1, m+1):
        d = [j*a+b for a,b in zip(d+[0], [0]+d)]
    rows = []
    for j in range(1, m+1):
        p = [0]*m
        p[-1] = 1
        for k in range(m-1, 0, -1):
            p[k-1] = d[k]-j*p[k]
        assert j*p[0] == d[0]
        rows.append(p)
    return rows

def ev(c, x):
    y = 0
    for v in reversed(c):
        y = y*x+v
    return y

def connected(lam, mu):
    occupied = [(i, i+(mu[i] if i < len(mu) else 0), i+w-1)
                for i,w in enumerate(lam)
                if i >= len(mu) or w > mu[i]]
    return (len(occupied) >= 2 and occupied[0][0] == 0 and
            occupied[1][0] == 1 and
            all(i+1 == j and max(a,c) <= min(b,d)
                for (i,a,b),(j,c,d) in zip(occupied, occupied[1:])))

def negative_integer(c):
    p = sp.Poly.from_list(c[::-1], L, domain=sp.ZZ)
    points = {0}
    for (lo,hi), _ in p.intervals(inf=0, eps=sp.Rational(1,4)):
        for end in (lo,hi):
            f = int(sp.floor(end))
            points.update(i for i in range(f-1,f+3) if i >= 0)
    return next((i for i in sorted(points) if ev(c,i) < 0), None)

def direct(core, mu, length):
    # Unrefined strict-chain sum on the actual extended interval.
    lam = (core[0]+length,)+core[1:]
    mu = mu+(0,)*(len(lam)-len(mu))
    states = []
    def visit(prefix):
        i = len(prefix)
        if i == len(lam):
            states.append(prefix)
            return
        top = min(lam[i], max(0,prefix[-1]-1)) if i else lam[i]
        for w in range(mu[i], top+1):
            visit(prefix+(w,))
    visit(())
    idx = {s:i for i,s in enumerate(states)}
    edges = {}
    for i,s in enumerate(states):
        for r,w in enumerate(s):
            if w < lam[r]:
                u = s[:r]+(w+1,)+s[r+1:]
                if u in idx:
                    edges.setdefault((r,w),[]).append((i,idx[u]))
    ordered = [edges[c] for c in sorted(edges)]
    v = [0]*len(states)
    v[idx[mu]] = 1
    counts = []
    for k in range(1,sum(lam)-sum(mu)+1):
        z = v.copy()
        for group in ordered:
            for i,j in group:
                z[j] += z[i]
        v = [a-b for a,b in zip(z,v)]
        counts.append(v[idx[lam]])
    return sum(Fraction((-1)**k*a,k+1) for k,a in enumerate(counts)), counts

def scan(q):
    start = monotonic()
    parts = [tuple(k for k in range(q,0,-1) if mask & (1 << (k-1)))
             for mask in range(1 << q)]
    def bits(p):
        return sum(((1 << w)-1) << (q*i) for i,w in enumerate(p))
    ds = list(map(bits,parts))
    tails = [bits(p[1:]) for p in parts]
    index = {x:i for i,x in enumerate(ds)}
    moves = []
    for r in range(q):
        for k in range(q-r):
            bit = 1 << (q*r+k)
            pairs = [(i,index[x|bit]) for i,x in enumerate(ds)
                     if not x & bit and (x|bit) in index]
            if pairs:
                a,b = zip(*pairs)
                moves.append((np.array(a),np.array(b)))

    targets = []
    for j,beta in enumerate(parts):
        if not beta or beta[0] != q:
            continue
        lam = (q+1,)+beta
        for i,mu in enumerate(parts):
            if not tails[i] & ~ds[j] and connected(lam,mu):
                targets.append((i,j,lam,mu,sum(lam)-sum(mu)))
    ii = np.array([s[0] for s in targets])
    jj = np.array([s[1] for s in targets])

    # The crossing matrix B allows exactly the steps where v enters.
    # (1-x) Z R + x R Z = B, so R_0=Z^{-1}B and
    # R_d=R_{d-1}-Z^{-1}R_{d-1}Z. The desired H(L) is integral_0^1 x^L R(x) dx.
    # Z factors into elementary cell-addition matrices in row-major order:
    # each interval has precisely one chain adding its cells in that order.
    R = np.array([[int(not a & ~b) for b in ds] for a in tails], dtype=object)
    for a,b in moves:
        R[a,:] -= R[b,:]
    digits = []
    for d in range((q+1)*(q+2)//2):
        digits.append(R[ii,jj].tolist())
        W = R.copy()
        for a,b in moves:
            W[a,:] -= W[b,:]
            W[:,b] += W[:,a]
        R = R-W
        if not R.any():
            break
    assert not R.any()
    mixed = zeros = 0
    mins = [None,None]
    for (_,_,lam,mu,m),rs in zip(targets,zip(*digits)):
        assert not any(rs[m:])
        c = [0]*m
        for r,row in zip(rs,basis(m)):
            if r:
                c = [v+r*w for v,w in zip(c,row)]
        if min(c) < 0:
            mixed += 1
            bad = negative_integer(c)
            if bad is not None:
                exact = Fraction(ev(c,bad)*factorial(bad),factorial(m+bad))
                check,counts = direct(lam,mu,bad)
                assert check == exact < 0
                print("NEGATIVE", "core",lam,"mu",mu,"L",bad,
                      "extended lambda",(lam[0]+bad,)+lam[1:],
                      "H",exact,"strict chain counts",counts,flush=True)
                return False
        zeros += (c[0] == 0)
        for k,h in enumerate((Fraction(c[0],factorial(m)),
                              Fraction(ev(c,32)*factorial(32),factorial(m+32)))):
            if mins[k] is None or h < mins[k][0]:
                mins[k] = (h,lam,mu)
        if (lam,mu) in [((2,1),()), ((9,8,7,5,3,1),(7,4,2))]:
            h3, _ = direct(lam,mu,3)
            assert h3 == Fraction(ev(c,3)*6,factorial(m+3))
            den = sp.prod(L+j for j in range(1,m+1))
            print("Example:",lam,mu,"H(L) =",
                  sp.factor(sp.Poly.from_list(c[::-1],L).as_expr()/den),
                  "independent H(3) =",h3,flush=True)
    print("q =",q,"cores =",len(targets),"needed root isolation =",mixed,
          "zero at L=0 =",zeros,"min H(0), min H(32) =",mins,
          "seconds =",round(monotonic()-start,2),flush=True)
    return True

for q in range(1,9):
    if not scan(q):
        break
```
