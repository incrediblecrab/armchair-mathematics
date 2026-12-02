```python
from collections import Counter, defaultdict
from math import gcd

# Independent symbolic check of the singular KdV flow in the hypothesis.
# A monomial (i,j,...) denotes u^(i) u^(j) ... with h=1.
# Use the diagonal resolvent R = sum R_n t^n, normalized by
# R^2 = 1 + t*(8*u*R^2 + 2*R*R'' - (R')^2).
# Its derivative gives the Lenard recursion; the time-b flow is
# R_{b+1}' / (4^(b+1) * (2b+1)!!).
def deriv(poly):
    out = defaultdict(int)
    for mon, coef in poly.items():
        for i, mult in Counter(mon).items():
            j = mon.index(i)
            new = tuple(sorted(mon[:j] + mon[j+1:] + (i+1,)))
            out[new] += mult*coef
    return dict(out)

def add_product(out, a, b, scale):
    for m, x in a.items():
        for n, y in b.items():
            out[tuple(sorted(m+n))] += scale*x*y

one = {(): 1}
R, Rx, Rxx, square = [one], [{}], [{}], [one]
primes = (5,7,11,13,17,19,23,29,31,37)
for n in range(1, (max(primes)+1)//2 + 1):
    rhs = defaultdict(int)
    add_product(rhs, {(0,): 1}, square[n-1], 8)
    for i in range(n):
        j = n-1-i
        add_product(rhs, R[i], Rxx[j], 2)
        add_product(rhs, Rx[i], Rx[j], -1)
    square.append({m:c for m,c in rhs.items() if c})
    for i in range(1,n):
        add_product(rhs, R[i], R[n-i], -1)
    assert all(c % 2 == 0 for c in rhs.values())
    R.append({m:c//2 for m,c in rhs.items() if c})
    Rx.append(deriv(R[n]))
    Rxx.append(deriv(Rx[n]))

    p = 2*n-1
    if p not in primes:
        continue
    s = n-1
    # F = 4^s*(2s+1)!! * (time-s flow), with leading coefficient 1.
    assert all(c % 4 == 0 for c in Rx[n].values())
    F = {m:c//4 for m,c in Rx[n].items() if c}
    leading = F.pop((p,))
    nonlinear_gcd = gcd(*F.values())
    survivors = [(m,c%p) for m,c in F.items() if c%p]
    normalized_leading = leading*pow(4**s,-1,p) % p
    print("p, nonlinear terms, gcd, surviving nonlinear terms, normalized linear residue:",
          p,len(F),nonlinear_gcd,len(survivors),normalized_leading,flush=True)
    if survivors or normalized_leading != 1:
        print("first discrepancies:",survivors[:3],flush=True)
    if p == 5:
        print("4^2 * 5!! * time-2 flow, jet monomials:", sorted({(p,):leading,**F}.items()))
```
