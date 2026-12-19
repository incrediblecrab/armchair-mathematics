```python
from collections import defaultdict
from functools import cache
from fractions import Fraction
from math import comb
import sympy as sp

a, b, c, d = sp.symbols("a b c d")
p16 = (1+b)/a
p25 = (1+b*d)/c
p46 = (1+c)/d
p15 = (1+p16*p25)/b
p24 = (1+p25)/d
p14 = (p46+p16*p24)/b
factors = []
for chord, expr, den in zip(("15","24","14","16"), (p15,p24,p14,p16),
                            (a*b*c,c*d,a*b*c*d,a)):
    poly = sp.Poly(sp.cancel(expr*den), a,b,c,d)
    factors.append([(e,int(v)) for e,v in poly.terms()])
    print("Ptolemy", chord, "numerator:", poly.as_expr(), "denominator:", den)

def choose(n,k):
    return comb(n,k) if 0 <= k <= n else 0

@cache
def subset_counts(r,s,t):
    # x X-sites lie in the shared block; k of these are also Z-sites.
    R,S,N = r+t,s+t,r+s+t
    out = defaultdict(int)
    for i in range(R+1):
        for h in range(S+1):
            for x in range(max(0,i-r),min(i,t)+1):
                for k in range(max(0,h-(S-x)),min(x,h)+1):
                    ways = comb(t,x)*comb(r,i-x)*comb(x,k)*comb(S-x,h-k)
                    free = N-i-h+k
                    for l in range(free+1):
                        out[i,h,l] += ways*comb(free,l)
    return out

def multiply(P,F):
    out = defaultdict(int)
    for (A,B,C,D),n in P.items():
        for (u,v,w,z),m in F:
            out[A+u,B+v,C+w,D+z] += n*m
    return out

limit = 10
objects = terms = 0
stats = [[0,0,0,0] for _ in range(4)]
best = [None]*4
best_mixed = [None]*4

def visit(params,P,start):
    global objects,terms
    r,s,t,p = params
    R = r+t
    expected = {}
    for (i,h,l),v in subset_counts(r,s,t).items():
        top = p+R-i
        for z in range(top+1):
            expected[i,z+l,i+h,l] = v*comb(top,z)
    if expected != P:
        key = next(k for k in expected.keys() | P.keys() if expected.get(k,0) != P.get(k,0))
        raise AssertionError(("coefficient mismatch",params,key,expected.get(key,0),P.get(key,0)))
    objects += 1
    terms += len(P)
    den = (r+t+p,r+t,r+s+t,s+t)
    for j in range(4):
        rows = defaultdict(dict)
        for e,v in P.items():
            rows[e[:j]+e[j+1:]][e[j]] = v
        stats[j][0] += len(rows)
        for fixed,row in rows.items():
            lo,hi = min(row),max(row)
            if hi > lo:
                stats[j][1] += 1
            if len(row) != hi-lo+1:
                raise AssertionError(("gap",params,den,j,fixed,sorted(row.items())))
            for q in range(lo+1,hi):
                L,V,U = row[q-1],row[q],row[q+1]
                n,m = V*V,L*U
                if n < m:
                    raise AssertionError(("negative determinant",params,den,j,fixed,q,(L,V,U)))
                stats[j][2] += 1
                stats[j][3] += (n == m)
                for record in ((best,best_mixed) if min(params)>0 else (best,)):
                    old = record[j]
                    if old is None or n*old[1] < old[0]*m:
                        e = fixed[:j]+(q,)+fixed[j:]
                        mid = tuple(v-w for v,w in zip(e,den))
                        record[j] = (n,m,params,mid,(L,V,U))
    if sum(params) < limit:
        for j in range(start,4):
            nxt = list(params)
            nxt[j] += 1
            visit(tuple(nxt),multiply(P,factors[j]),j)

visit((0,0,0,0),{(0,0,0,0):1},0)
print("total degree <=",limit,"products",objects,"distinct terms counted per product",terms)
for j,name in enumerate("abcd"):
    print(name,"(nonzero slices, nonsingletons, positive triples, equalities)",stats[j])
    for label,record in (("all",best),("all four factors present",best_mixed)):
        n,m,params,mid,triple = record[j]
        print("  minimum",label,Fraction(n,m),"powers",params,"Laurent midpoint",mid,"triple",triple)

# Independently extract the proposed slice by discarding positive b,d powers
# in each Ptolemy numerator before multiplying. No such term can return.
for m in (1,2,4,8,16,32):
    P = {(0,0,0,0):1}
    for F in factors:
        face = [(e,v) for e,v in F if e[1]==e[3]==0]
        for _ in range(m):
            P = multiply(P,face)
    row = {e[0]:v for e,v in P.items() if e[2]==2*m}
    assert row == {q:comb(2*m,q)**2 for q in range(2*m+1)}
    ratio,q = min((Fraction(row[q]**2,row[q-1]*row[q+1]),q) for q in range(1,2*m))
    print("balanced m",m,"minimum ratio",ratio,"at numerator A",q,
          "Laurent midpoint",(-2*m,-2*m,-m,-2*m),
          "triple",(row[q-1],row[q],row[q+1]))
```
