```python
from collections import defaultdict
from fractions import Fraction
from math import comb
import sympy as sp

a,b,c,d = xs = sp.symbols("a b c d")
p35 = (1+b)/d
p03 = (a*p35+c)/b
p26 = (a+b)/c
factors = [(1+p03)/a, (1+p26*p35)/b, (1+p26)/a]  # 13,36,16
X,Y,Z = c/b, a*(1+b)/(c*d), b/a
assert all(sp.cancel(p-f)==0 for p,f in zip(
    factors, [(1+X+X*Y)/a, (1+Y+Y*Z)/b, (1+Z+Z*X)/c]))

def terms(f):
    ans = []
    for mon in sp.expand(f).as_ordered_terms():
        coeff, tail = mon.as_coeff_Mul()
        powers = tail.as_powers_dict()
        ans.append((tuple(int(powers[x]) for x in xs), int(coeff)))
    return ans

def mul4(poly, factor):
    out = defaultdict(int)
    for (a,b,c,d), val in poly.items():
        for (i,j,k,l), weight in factor:
            out[a+i,b+j,c+k,d+l] += val*weight
    return out

# A separate count: (u,v,z) exponents in the three homogeneous
# linear factors; the w exponent is total_degree-u-v.
hf = [((1,0,0),(0,1,0),(0,0,0)),
      ((1,0,1),(0,1,0),(0,0,0)),
      ((1,0,1),(0,1,1),(0,0,0))]
def mul3(poly, factor):
    out = defaultdict(int)
    for (u,v,z), val in poly.items():
        for i,j,k in factor:
            out[u+i,v+j,z+k] += val
    return out

limit = 14
fs = list(map(terms, factors))
stats = dict(products=0, coefficients=0, slices=0, positive_triples=0,
             equalities=0, gaps=0, lc_failures=0, unimodality_failures=0)
best = None
Pr,Hr = {(0,0,0,0):1},{(0,0,0):1}
for r in range(limit+1):
    Ps,Hs = Pr,Hr
    for s in range(limit-r+1):
        P,H = Ps,Hs
        for t in range(limit-r-s+1):
            n = r+s+t
            expected = {}
            for (u,v,k),h in H.items():
                w = n-u-v
                A,C = w-t,v-s
                j = k+A
                assert j>=0
                for L in range(j+1):
                    key = (A-r,L-s-C-A,C-t,-j)
                    assert key not in expected
                    expected[key] = h*comb(j,L)
            assert expected == P, (r,s,t)
            slices = defaultdict(dict)
            for (ea,eb,ec,ed),val in P.items():
                slices[ea,eb,ec][-ed] = val
            stats["products"] += 1
            stats["coefficients"] += len(P)
            stats["slices"] += len(slices)
            for fixed, arr in slices.items():
                lo,hi = min(arr),max(arr)
                stats["gaps"] += hi-lo+1-len(arr)
                if hi-lo<2:
                    continue
                seq = [arr.get(j,0) for j in range(lo,hi+1)]
                peak = seq.index(max(seq))
                stats["unimodality_failures"] += not (
                    all(x<=y for x,y in zip(seq[:peak],seq[1:peak+1])) and
                    all(x>=y for x,y in zip(seq[peak:],seq[peak+1:])))
                for j,(x,y,z) in enumerate(zip(seq,seq[1:],seq[2:]),lo+1):
                    D = y*y-x*z
                    stats["lc_failures"] += D<0
                    if x*y*z:
                        stats["positive_triples"] += 1
                        stats["equalities"] += D==0
                        if min(r,s,t)>0 and (best is None or
                                y*y*best[0].denominator < x*z*best[0].numerator):
                            best = Fraction(y*y,x*z),(r,s,t),fixed,j,(x,y,z)
            if t<limit-r-s:
                P,H = mul4(P,fs[2]),mul3(H,hf[2])
        if s<limit-r:
            Ps,Hs = mul4(Ps,fs[1]),mul3(Hs,hf[1])
    if r<limit:
        Pr,Hr = mul4(Pr,fs[0]),mul3(Hr,hf[0])
print("degree cutoff",limit,stats)
print("minimum interior ratio with all three powers positive:",best)
```
