```python
from itertools import permutations
from fractions import Fraction
import sympy as s
import numpy as np
from sympy.polys.rings import ring

# Compute the signed cofactors of the last column over Z[x,m].
A, x, m = ring("x,m", s.ZZ)
zero = A.zero
rows = [[zero, (2*m+1)*x, -m, zero]]
for _ in range(4):
    b = rows[-1]
    rows.append([
        (1-x*x)*b[j].diff(x) + m*((2*j-3)*x*b[j]
        + ((4-j)*b[j-1] if j else zero)
        - ((j+1)*b[j+1] if j < 3 else zero))
        for j in range(4)
    ])

M, d = s.symbols("m d")
cof = []
for i in range(5):
    minor = rows[:i] + rows[i+1:]
    total = zero
    for perm in permutations(range(4)):
        inv = sum(perm[a] > perm[b] for a in range(4) for b in range(a+1, 4))
        term = A.one
        for j, k in enumerate(perm):
            term *= minor[j][k]
        total += (-1)**(i+inv)*term
    cof.append(total)

deg = [max(a for a, b in h) for h in cof]
shift = max(i+e for i, e in enumerate(deg))
lead = s.factor(sum(
    (-1)**i*s.rf(d, i)*sum(int(v)*M**b for (a,b),v in h.items() if a == shift-i)
    for i,h in enumerate(cof)
))
claimed = 48*M**5*(M+1)**3*(2*M+1)**2*(d-3*M)*(d-M-1)*(d+M)*(d+3*M+3)
print("cofactor x-degrees:", deg, "maximum shift:", shift)
print("leading multiplier:", lead, "ratio to claimed:", s.cancel(lead/claimed))
print("multiplier at d = 3m+1 mod p:", s.factor(lead.subs(d, 3*M+1)), flush=True)

# Independently count the union of the three zero sets for every stated center.
groups = {}
examples = {}
failures = []
for prime in s.primerange(3, 3001):
    p = int(prime)
    n = (p-1)//2
    lo = (p+1)//3  # ceil((p-1)/3)
    if lo > n-1:
        continue
    is_nr = np.ones(p, dtype=bool)
    is_nr[(np.arange(p, dtype=np.int64)**2) % p] = False
    c = np.flatnonzero(is_nr).astype(np.int64)
    assert len(c) == n
    old = np.ones(n, dtype=np.int64)
    cur = old.copy()
    key = (p % 4, "p<=100" if p <= 100 else "101..1000" if p <= 1000 else "1001..3000")
    g = groups.setdefault(key, dict(primes=0, triples=0, eligible=0, hits=0, columns=0,
                                    repeats=0, violations=0, covers=0, best=None))
    g["primes"] += 1
    for r in range(1, n):
        nxt = (((2*r+1)*(c if r & 1 else 1)*cur-r*old)*pow(r+1, -1, p)) % p
        if r >= lo:
            masks = (old == 0, cur == 0, nxt == 0)
            z = tuple(int(np.count_nonzero(a)) for a in masks)
            hit = masks[0] | masks[1] | masks[2]
            D = int(np.count_nonzero(hit))
            U = n-D
            LB = (2*p-3*r-9+9)//10
            repeat = sum(z)-D
            eligible = sum(k//2 for k in (r-1,r,r+1)) >= n
            g["triples"] += 1
            g["eligible"] += int(eligible)
            g["hits"] += D
            g["columns"] += n
            g["repeats"] += repeat
            g["violations"] += int(U < LB)
            g["covers"] += int(U == 0)
            if (U < LB or repeat or not U) and len(failures) < 10:
                failures.append((p,r,z,U,LB,repeat))
            rec = (Fraction(U,n),p,r,z,U,LB)
            if eligible and (g["best"] is None or rec < g["best"]):
                g["best"] = rec
                examples[key] = (p, r, c.copy(), tuple(tuple(map(int,c[a])) for a in masks))
        old, cur = cur, nxt

for key,g in sorted(groups.items()):
    print(key, g)
print("exceptions (p,m,row counts,U,bound,repeats):", failures)

# Rebuild one high-coverage example per congruence class directly from
# Rodrigues' coefficients, without using any values from the recurrence.
for cls in (1,3):
    p,r,c,expected = examples[(cls,"101..1000")]
    fact = [1]
    for j in range(1,p):
        fact.append(fact[-1]*j % p)
    def choose(a,b):
        return fact[a]*pow(fact[b]*fact[a-b] % p,-1,p) % p
    values = []
    for t in (r-1,r,r+1):
        a = np.zeros_like(c)
        for k in range(t//2+1):
            coef = (-1)**k*choose(t,k)*choose(2*t-2*k,t) % p
            a = (a*c+coef) % p
        values.append(a*pow(2,-t,p) % p)
    roots = tuple(tuple(map(int,c[a == 0])) for a in values)
    assert roots == expected
    h = int(np.flatnonzero((values[0] != 0) & (values[1] != 0) & (values[2] != 0))[0])
    print("Rodrigues check: p,m =",p,r,"root sets =",roots,
          "missed c, Euler power, three Q values =",int(c[h]),pow(int(c[h]),(p-1)//2,p),
          tuple(int(a[h]) for a in values))
```
