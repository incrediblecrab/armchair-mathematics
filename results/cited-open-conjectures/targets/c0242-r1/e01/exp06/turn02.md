```python
from itertools import combinations
from math import comb
from time import monotonic
from collections import Counter
import sympy as sp
from sympy.polys.densetools import dup_shift
from sympy.polys.euclidtools import dup_resultant
from sympy.polys.domains import ZZ

try:
    from flint import fmpz_poly
except ImportError:
    fmpz_poly = None

def times_linear(v, b):
    return [v[0]*b] + [x+b*y for x,y in zip(v,v[1:])] + [v[-1]]

def term_table(a, d):
    # Ascending X coefficients, with the immaterial overall (-1)^a removed.
    v = [1]
    for j in range(d):
        v = times_linear(v, a+j+1)
    terms = []
    for j in range(d+1):
        t = times_linear(v, -2*(a+j)**2)
        terms.append(t if j%2 == 0 else [-x for x in t])
        if j != d:
            b = a+j+1
            q = [v[-1]]
            for x in reversed(v[1:-1]):
                q.append(x-b*q[-1])
            assert v[0] == b*q[-1]
            v = times_linear(q[::-1], -a-j)
    return terms

def patterns(d):
    for r,gap in ((3,2),(4,3)):
        for mid in combinations(range(gap,d-gap+1), r-2):
            J = (0,*mid,d)
            if all(y-x >= gap for x,y in zip(J,J[1:])):
                yield J

def coeffs(T,J):
    v = list(map(sum,zip(*(T[j] for j in J))))
    while v and not v[-1]:
        v.pop()
    return v

def resultant(v,m):
    # Fixed generic degrees m,m-1. When the leading term drops both
    # polynomials lose degree, so their padded Sylvester determinant is zero.
    if len(v) != m+1:
        return 0
    p = v[::-1]
    q = [x-y for x,y in zip(p,dup_shift(p,-1,ZZ))][1:]
    assert q and q[0]
    if fmpz_poly is not None:
        return int(fmpz_poly(v).resultant(fmpz_poly(q[::-1])))
    return int(dup_resultant(p,q,ZZ))

def right_differences(values):
    diag = []
    while values:
        diag.append(values[-1])
        values = [b-a for a,b in zip(values,values[1:])]
    while diag and not diag[-1]:
        diag.pop()
    return diag

def one_sign(diag):
    return bool(diag and diag[0] and all(x* (1 if diag[0]>0 else -1) >= 0 for x in diag))

def translate_backward(diag,b):
    # nabla^i R(t+b) from nabla^k R(t), using (1-nabla)^(-b).
    w = [comb(b+j-1,j) for j in range(len(diag))]
    return [sum(x*y for x,y in zip(diag[i:],w)) for i in range(len(diag))]

start = monotonic()
tot = {3:Counter(),4:Counter()}
print("resultant backend:", "flint" if fmpz_poly else "sympy", flush=True)
for d in range(4,27):
    # Both total degrees are at most d+2,d+1. In a Sylvester term the sum
    # of X indices is m*(m-1), giving deg_a Res <= (d+2)*(d+1).
    D = (d+2)*(d+1)
    tables = [term_table(a,d) for a in range(D+1)]
    incomplete = False
    for J in patterns(d):
        if monotonic()-start > 235:
            incomplete = True
            break
        r = len(J)
        C = tot[r]
        vs = [coeffs(T,J) for T in tables]
        # Every coefficient is a polynomial in a of degree <= d+2.
        m = max(map(len,vs))-1
        assert m >= 2
        vals = [resultant(v,m) for v in vs]
        diag = right_differences(vals)
        C["patterns"] += 1
        if not diag:
            C["identically_zero_resultant"] += 1
            print("IDENTICALLY ZERO",J,flush=True)
            continue
        C["max_resultant_degree"] = max(C["max_resultant_degree"],len(diag)-1)
        if one_sign(diag):
            C["excluded_all_a_above_D"] += 1
        elif one_sign(translate_backward(diag,2**20+1-D)):
            C["excluded_all_a_above_previous_search"] += 1
        else:
            C["unresolved_tail"] += 1
            print("UNRESOLVED TAIL",J,flush=True)
        for a,val in enumerate(vals):
            if a < (1 if r==3 else 2) or val:
                continue
            S = tuple(a+j for j in J)
            X = sp.Symbol("X")
            P = sp.Poly.from_list(vs[a][::-1],X,domain=ZZ)
            G = P.gcd(P.shift(-1))
            for h in G.ground_roots():
                if h.is_Integer:
                    H = int(h)
                    if H >= max(4097,S[-1]+(2 if r==3 else 4)):
                        print("HIT",S,H,"P values",P.eval(H),P.eval(H-1),flush=True)
                        n = 2*H-1
                        K = sorted({k for s in S for k in (H-1-s,H-s,H-1+s,H+s)})
                        from fractions import Fraction
                        w,weights = Fraction(1),{}
                        for k in range(min(K),max(K)+1):
                            if k in K: weights[k] = w
                            w *= Fraction(k-n,k+1)
                        for j in range(len(K)):
                            z = sum(w*k**j for k,w in weights.items())
                            print("normalized m",j,str(z),flush=True)
                            if z: break
                        raise SystemExit
                    C["inadmissible_integer_pairs"] += 1
    print("span",d,"complete",not incomplete,"cumulative",{r:dict(c) for r,c in tot.items()},
          "seconds",round(monotonic()-start,1),flush=True)
    if incomplete:
        break
```
