```python
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from math import lcm
import sympy as s
from sympy.polys.fields import field

# Check Rogers constancy as a rational-function identity on four independent
# Y-generators: sum_k w_k y_k wedge (1+y_k) = 0 suffices. Separately test
# whether omitting the symmetrizer actually changes the analytic function.
def audit(name, G, D, batches, P, ds):
    F, *initial = field("a,b,c,d", s.QQ)
    factor_id = {}

    def fid(f):
        if f not in factor_id:
            factor_id[f] = len(factor_id)
        return factor_id[f]

    @lru_cache(None)
    def factors(poly):
        c, fs = poly.factor_list()
        c = s.QQ.to_sympy(c)
        out = Counter()
        for f, m in fs:
            c *= s.QQ.to_sympy(f.LC)**m
            out[fid(("poly", f.monic()))] += m
        for sign, integer in [(1, abs(int(c.p))), (-1, int(c.q))]:
            for p, m in s.factorint(integer).items():
                out[fid(("prime", p))] += sign*m
        return out

    def log_factors(y):
        out = factors(y.numer).copy()
        out.subtract(factors(y.denom))
        return {k:v for k,v in out.items() if v}

    def advance(y, K, J):
        new = y.copy()
        for j in J:
            for k in K:
                u = y[k]
                new[j] *= (1+u)**int(G[k,j]) * (u/(1+u))**int(D[k,j])
        for k in K:
            new[k] = 1/y[k]
        return new

    y = initial.copy()
    by_d = {d:Counter() for d in set(ds)}
    returns = []
    for sweep in range(1,P+1):
        for K,J in (batches,batches[::-1]):
            for k in K:
                u, w = log_factors(y[k]), log_factors(1+y[k])
                for i,e in u.items():
                    for j,f in w.items():
                        if i != j:
                            by_d[ds[k]][min(i,j),max(i,j)] += e*f*(1 if i<j else -1)
            y = advance(y,K,J)
        if y == initial:
            returns.append(sweep)
    assert P in returns
    keys = set().union(*(c.keys() for c in by_d.values()))
    den = lcm(*ds)
    weighted = [sum((den//d)*c[k] for d,c in by_d.items()) for k in keys]
    raw = [sum(c[k] for c in by_d.values()) for k in keys]
    assert not any(weighted)
    print(name, "unrestricted symbolic returns", returns,
          "nonzero wedge coefficients (inverse-d, unit)", (0,sum(map(bool,raw))),
          flush=True)

    def val2(q):
        def vp(i):
            return (i & -i).bit_length()-1
        return vp(q.numerator)-vp(q.denominator)

    # Coefficient of log(2) in twice a directional derivative of the
    # unnormalized Rogers sum. Nonzero is decisive: clearing denominators,
    # a vanishing rational combination of prime logs has every valuation zero.
    for point in [(1,1,1,1),(2,1,1,1),(2,3,5,7)]:
        for coord in range(4):
            y = list(map(Q,point))
            tangent = [Q(i==coord) for i in range(4)]
            dlog2 = {d:Q(0) for d in set(ds)}
            for _ in range(P):
                for K,J in (batches,batches[::-1]):
                    nxt = tangent.copy()
                    for k in K:
                        u, t = y[k], tangent[k]
                        dlog2[ds[k]] += t*(val2(1+u)-u/(1+u)*val2(u))
                        nxt[k] = -t
                        for j in J:
                            nxt[j] += t*(int(G[k,j])*u+int(D[k,j]))/(1+u)
                    tangent, y = nxt, advance(y,K,J)
            assert tuple(y)==point and tangent==[Q(i==coord) for i in range(4)]
            assert sum(q/d for d,q in dlog2.items())==0
            if sum(dlog2.values()):
                print("  analytic unit-weight sum NONCONSTANT: point",point,
                      "log-coordinate",coord,"exact log(2) coefficient",str(sum(dlog2.values())),
                      "by symmetrizer class",{d:str(q) for d,q in dlog2.items()},flush=True)
                return
    print("  no nonzero log(2) derivative detected at these points",flush=True)

A = s.Matrix([[0,2],[1,0]])
H = s.Matrix([[0,1],[1,0]])
Z = s.zeros(2)
audit("valued non-tensor B2 twist",s.diag(A,A),Z.row_join(A).col_join(A.row_join(Z)),
      ((0,2),(1,3)),8,[1,2,1,2])
audit("B2 x A2",s.kronecker_product(A,s.eye(2)),s.kronecker_product(s.eye(2),H),
      ((0,3),(1,2)),7,[1,1,2,2])
```
