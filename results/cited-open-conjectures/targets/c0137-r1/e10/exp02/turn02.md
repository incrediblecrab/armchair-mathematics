```python
from collections import Counter
from functools import cache
from math import isqrt, prod
import sympy as s

x = s.symbols("x")
limit = 4000
pairs = sorted((p*q, p, q) for p in s.primerange(5, isqrt(limit)+1)
               for q in s.primerange(p+1, limit//p+1))
Dmax = max((p-1)*(q-1)//2 for _, p, q in pairs)
bound = Dmax * (1 + (2*Dmax*Dmax).bit_length())

@cache
def at2(k):
    return ((1 << k)-1) // prod(at2(j) for j in s.divisors(k)[:-1])

# E(1)=1, so neither order 1 nor any prime-power order can divide E.
orders = sorted((int(v), k, at2(k))
                for k, v in enumerate(s.sieve.totientrange(1, bound+1), 1)
                if v <= Dmax and len(s.factorint(k)) >= 2)

@cache
def cyclo(k):
    return s.Poly(s.cyclotomic_poly(k, x, polys=True), x, domain=s.ZZ)

def extract(p, q):
    D = (p-1)*(q-1)//2
    a, b = (p+1)//2, (q+1)//2
    u, r = a+b-1, (p*q+1)//2
    h = [0]*(D+1)
    for i, t in [(0,1), (a,-1), (b,-1), (u,1)]:
        for j in (i, u+r-i):
            if j <= D:
                h[j] += t
    for step in (p,q):
        for i in range(step,D+1):
            h[i] += h[i-step]
    assert h == h[::-1] and sum(h) == 1 and h[0] == 1
    v = ((1+(1<<u))*(1+(1<<r)) - (1<<a) - (1<<b)
         - (1<<(u+r-a)) - (1<<(u+r-b))) // (((1<<p)-1)*((1<<q)-1))
    return h, v

def strip(h, val):
    H, removed = None, []
    D = len(h)-1
    for d, k, z in orders:
        if d > D:
            break
        if val % z:
            continue
        if H is None:
            H = s.Poly.from_list(h[::-1], x, domain=s.ZZ)
        C, m = cyclo(k), 0
        while H.degree() >= d:
            Q, R = H.div(C)
            if not R.is_zero:
                break
            H, m = Q, m+1
            val //= z
        if m:
            removed.append((k,m))
    return (h if H is None else list(map(int,H.all_coeffs()[::-1]))), sorted(removed)

def obstruction(h):
    D = len(h)-1
    # The discrepancy is even in x and reciprocal, so half its coefficients suffice.
    for j in range(1, D//2+1):
        a = (-1)**j*h[j]**2 - h[j]
        a += 2*sum((-1)**i*h[i]*h[2*j-i] for i in range(j))
        if a % 4:
            return 2*j, a
    return None

totals, residues, even_patterns = Counter(), Counter(), Counter()
survivors, changes, repeated = [], [], []
for n,p,q in pairs:
    e,val = extract(p,q)
    if n in (505,697,1073) or n < 100:
        assert e == list(map(int,cyclo(n).all_coeffs()[::-2]))
        assert val == sum(t<<i for i,t in enumerate(e))
    h, removed = strip(e,val)
    assert h == h[::-1] and len(h)%2 == 1
    even = tuple((k,m) for k,m in removed if k%2 == 0)
    if even:
        even_patterns[even] += 1
    if any(m > 1 for k,m in removed):
        repeated.append((n,removed))
    defect = obstruction(h)
    a,b = (p+1)//2,(q+1)//2
    prediction = a if a%2==0 else b if b%2==0 else a+b
    if defect and defect[0] != prediction:
        changes.append((n,p,q,prediction,defect,even))
    if not defect and len(h)>1:
        survivors.append((n,p,q,len(h)-1,removed))
    status = "constant" if len(h)==1 else "survives" if not defect else "obstructed"
    totals[status] += 1
    totals["with cyclotomics"] += bool(removed)
    totals["with even cyclotomics"] += bool(even)
    residues[(p%4,q%4,status)] += 1
print("all distinct primes 5 <= p < q, pq <=",limit, "count",len(pairs))
print("totals",dict(totals),"classes",sorted(residues.items()))
print("nonconstant mod-4 survivors",survivors)
print("even cyclotomic patterns",even_patterns.most_common(30))
print("first obstruction differs from sparse-numerator prediction",len(changes),changes[:20])
print("repeated cyclotomics",repeated[:20],"number",len(repeated))
```
