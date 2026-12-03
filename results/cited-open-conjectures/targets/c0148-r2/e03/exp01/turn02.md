```python
from wilson_fiverow_complement_experiment import run, dom
from collections import Counter
from itertools import combinations
import sympy as sp

def times_binomial(P, e):
    R = P.copy()
    for d, v in P.items():
        R[d + e] -= v
    return Counter({d:v for d,v in R.items() if v})

def inspect(h, polys):
    mu = (4*h, 4*h, h-1, h-1)
    n = sum(mu)
    nm = sum(i*r for i,r in enumerate(mu))
    A = sum(r*(r-1)//2 for r in mu)
    pairs = list(combinations(range(5), 2))
    live = [a for a,P in polys.items() if P]
    top = [a for a in live if not any(a != b and dom(b,a) for b in live)]
    print("h, q-shift, support equals dominance ideal:", h, h*(n+nm),
          all(bool(P) == any(dom(b,a) for b in top) for a,P in polys.items()))
    print("support endpoint sums:", Counter(min(P)+max(P) for P in polys.values() if P))
    print("palindromic, unit endpoints, total nonzero targets:",
          sum(all(P.get(min(P)+max(P)-d,0)==v for d,v in P.items())
              for P in polys.values() if P),
          sum(P[min(P)]==P[max(P)]==1 for P in polys.values() if P), len(live))

    # Independent full-polynomial principal-specialization check. Multiply
    # both sides by the common Weyl denominator at (1,q^h,...,q^(4h)).
    lhs = Counter()
    for a in live:
        p = a + (0,)*(5-len(a))
        off = h*sum(i*r for i,r in enumerate(p))
        term = Counter({d+off:v for d,v in polys[a].items()})
        for i,j in pairs:
            term = times_binomial(term, h*(p[i]-p[j]+j-i))
        lhs.update(term)
    rhs = Counter({h*nm+A:1})
    for i,r in enumerate(mu):
        for j in range(r):
            e = h*(5-i)-j
            assert e > 0
            new = Counter()
            for d,v in rhs.items():
                for s in range(e):
                    new[d+s] += v
            rhs = new
    for i,j in pairs:
        rhs = times_binomial(rhs,h*(j-i))
    assert lhs == rhs
    print("principal specialization agrees in every degree", flush=True)

    q = sp.Symbol("q")
    for a in top:
        P = polys[a]
        lo = min(P)
        primitive = sp.Poly.from_dict({(d-lo,):v for d,v in P.items()}, q, domain=sp.ZZ)
        unit, factors = sp.factor_list(primitive)
        cyclo = {sp.Poly(sp.cyclotomic_poly(i,q),q,domain=sp.ZZ):i
                 for i in range(1,2*max(mu)+11)}
        print("top target, lowest degree, unit, (cyclotomic index or factor, multiplicity):",
              a, lo, unit, [(cyclo.get(f,f.as_expr()),m) for f,m in factors], flush=True)

if "P2" not in globals():
    P2 = run(2)
inspect(2,P2)
P3 = run(3)
inspect(3,P3)
```
