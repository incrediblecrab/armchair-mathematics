```python
from collections import Counter
from itertools import combinations_with_replacement
from math import gcd
import sympy as s

x, y = s.symbols("x y")

def phi(n):
    return s.Poly(s.cyclotomic_poly(n, x), x, domain=s.ZZ)

# Recover the four residual-2 cases from the first specializations.
deg = {a:int(s.totient(a)) for a in range(1,31) if s.totient(a) <= 8}
equal_pairs = set()
for a,b in combinations_with_replacement(deg,2):
    g = gcd(deg[a],deg[b])
    A,B = deg[a]//g,deg[b]//g
    if A == B:
        continue
    # At signed gap zero, coprimality of A,B and 1 <= P <= B give P=Q=1.
    for r in (0,1):
        for t in range(r,201,2):
            p,q = 1+B*t,1+A*t
            if s.isprime(p) and s.isprime(q) and a%p and b%q and a*p != b*q:
                equal_pairs.add(tuple(sorted((a*p,b*q))))
                break
assert len(equal_pairs) == 121
const = []
for n,m in sorted(equal_pairs):
    S = phi(n)+phi(m)
    c,U = S.primitive()
    if c == 2:
        fs = U.factor_list()[1]
        if all(f.is_cyclotomic for f,e in fs):
            orders = [(next(j for j in range(1,2*f.degree()**2+1)
                            if s.totient(j)==f.degree() and phi(j)==f),e) for f,e in fs]
            const.append((n,m,sorted(orders)))
print("All residual-2 pairs (n,m,cyclotomic orders and multiplicities):",const)

def subset_mask(ds):
    v = 1
    for d in ds:
        v |= v << d
    return v

def modular_certificate(n,m):
    S = phi(n)+phi(m)
    gap = abs(phi(n).degree()-phi(m).degree())
    C = S.gcd(s.Poly(x**gap-1,x,domain=s.ZZ))
    H = S.exquo(C)
    D = H.degree()
    possible = (1 << (D+1))-1
    used = []
    for p in s.primerange(2,150):
        f = s.Poly(H,x,modulus=p)
        assert f.degree() == D
        ds = sorted(int(h.degree()) for h,e in f.factor_list()[1] for _ in range(e))
        mask = subset_mask(ds)
        if possible & mask != possible:
            used.append((p,ds,mask))
            possible &= mask
        if possible == 1 | (1 << D):
            break
    assert possible == 1 | (1 << D), (n,m,possible)
    # Delete unnecessary primes while preserving the proof.
    for item in used[:]:
        other = (1 << (D+1))-1
        for u in used:
            if u != item:
                other &= u[2]
        if other == possible:
            used.remove(item)
    print("S at", (n,m), "gap",gap,"gcd(S,x^gap-1)",C.as_expr(),"residual degree",D,
          "factor-degree certificate",[(p,ds) for p,ds,_ in used],flush=True)

modular_certificate(161,510)
modular_certificate(173,690)

# Exhibit the family-level witnesses on the same line as the first example.
# n=7(3+4t), m=30(2+3t); t=5 gives (161,510).
F = s.Poly(phi(30).as_expr()*phi(7).as_expr().subs(x,x**3*y**4)
           + phi(7).as_expr()*phi(30).as_expr().subs(x,x**2*y**3),y,x,domain=s.ZZ)
rows = {}
for (i,j),c in F.terms():
    rows.setdefault(i,{})[(j,)] = c
rows = {i:s.Poly.from_dict(v,(x,),domain=s.ZZ) for i,v in rows.items()}
C = s.Poly(0,x,domain=s.ZZ)
for v in rows.values():
    C = C.gcd(v)
E = rows[max(rows)].exquo(C)
while E.TC() == 0:
    E = E.exquo(s.Poly(x,x,domain=s.ZZ))
print("line (7,30,3,2,4,3): x-content",C.as_expr(),"normalized top row",E.as_expr(),
      "gcd(top,top derivative)",E.gcd(E.diff()).as_expr())
for u in (2,-2,3):
    f = F.eval(x,u).primitive()[1]
    if f.degree() == F.degree(y) and f.is_irreducible:
        print("irreducible full-degree fiber x =",u,"degree",f.degree(),
              "sparse coefficients (y exponent, coefficient)",[(i[0],int(c)) for i,c in f.terms()])
        break
else:
    raise ArithmeticError("No full-degree irreducible fiber at the tested values")
```
