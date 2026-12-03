```python
from itertools import permutations
from math import comb
from functools import cache
import sympy as s

# Seek a uniform certificate, not another sample of weights or lines.
# A homogeneous nonnegative polynomial hyperbolic along (1,1,1) is stable:
# the positive orthant lies in the same component of its nonvanishing locus.
# Translate and permute the intercepts to (0,a,a+b), a,b >= 0.
# By homogeneity take (a,b)=(1,v), recovering a=0 by a limit.
t,v,l = s.symbols('t v l')
R = s.ZZ[v,l]
def triples(d):
    return [(i,j,d-i-j) for i in range(d+1) for j in range(d-i+1)]

@cache
def col(m,e,r):
    a = tuple(2*k+p for k,p in zip(m,(1-e,e,e)))
    terms = {}
    for h in triples(r):
        b = tuple(A+r-2*k for A,k in zip(a,h))
        if min(b)<0:
            continue
        d = [comb(B+k,k) for B,k in zip(b,h)]
        o = [comb(B+k-1,k-1) if k else 0 for B,k in zip(b,h)]
        D = (d[0]*d[1]*d[2]-d[0]*o[1]*o[2]-o[0]*d[1]*o[2]
             -o[0]*o[1]*d[2]-2*o[0]*o[1]*o[2])
        if D:
            terms[tuple(B//2 for B in b)] = D
    return terms

def line(m,e,r,abc):
    x = [s.Poly(t+a,t,domain=R) for a in abc]
    return sum(c*x[0]**i*x[1]**j*x[2]**k for (i,j,k),c in col(m,e,r).items())

def disc(f):
    b = f.all_coeffs()
    if len(b)==3:
        A,B,C = map(R.from_sympy,b)
        return B**2-4*A*C
    A,B,C,D = map(R.from_sympy,b)
    return B**2*C**2-4*A*C**3-4*B**3*D-27*A**2*D**2+18*A*B*C*D

axes = [(1,0,0),(0,1,0),(0,0,1)]
for e in (0,1):
    for r in (2,3,4):
        stats = [0,0,0]
        bad = []
        for perm in permutations(range(3)):
            abc = tuple((0,1,1+v)[j] for j in perm)
            f = [line(m,e,r,abc) for m in axes]
            # Pairwise compatibility suffices for joint compatibility of
            # univariate real-rooted polynomials with positive leading terms.
            for j,k in ((0,1),(0,2),(1,2)):
                g = disc(f[j]+f[k].mul_ground(l))
                p = s.Poly(R.to_sympy(g),v,l)
                stats[0] += 1
                if all(c>=0 for c in p.coeffs()):
                    stats[1] += 1
                    continue
                # Bernstein certificates after bisecting each positive ray at 1.
                cellok = True
                for revv, revl in ((0,0),(0,1),(1,0),(1,1)):
                    # ray variable = 1+u or 1/(1+u); clear positive denominators
                    dv,dl = p.degree(v),p.degree(l)
                    trans = s.Poly(0,v,l)
                    for (i,h),c in p.terms():
                        iv,ih = (dv-i if revv else i),(dl-h if revl else h)
                        trans += s.Poly.from_dict(
                            {(i1,h1):c*comb(iv,i1)*comb(ih,h1)
                             for i1 in range(iv+1) for h1 in range(ih+1)},(v,l))
                    if min(trans.coeffs())<0:
                        cellok = False
                if cellok:
                    stats[2] += 1
                else:
                    bad.append((perm,j,k))
        print("parity,block",e,r,"discriminants,direct certificates,subdivision certificates",
              stats,"uncertified",bad,flush=True)
```
