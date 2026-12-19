```python
from math import gcd, isqrt, prod
from fractions import Fraction
from collections import Counter
from sympy import factorint

def fourth_roots_of_one(q):
    n = q*q + 1
    factors = [int(l)**int(e) for l, e in factorint(n).items()]
    assert prod(factors) == n
    m, roots = 1, [0]
    for h in factors:
        local = (1,) if h == 2 else (1, h-1, q % h, (-q) % h)
        assert len(set(local)) == len(local)
        inv = pow(m, -1, h)
        roots = [r + m * (((a-r)*inv) % h) for r in roots for a in local]
        m *= h
    return roots

def is_convergent(p, q, k):
    # The two finite CF expansions of p/q give adjacent cylinders.
    # Their outer endpoints are mediants with the two Farey parents.
    v = pow(p, -1, q)
    a = (p*v - 1)//q
    return ((p+a)**4 < k*(q+v)**4 and
            k*(2*q-v)**4 < (2*p-a)**4)

counts = [Counter(), Counter()]  # global roots, mixed roots
best = {}
def record(key, value, data):
    if key not in best or value > best[key][0]:
        best[key] = (value, data)

pairs = 0
for q in range(100001, 125001):
    q2 = q*q
    n, q4 = q2+1, q2*q2
    roots = fourth_roots_of_one(q)
    global_roots = {1, n-1, q, n-q}
    groups = (global_roots, [r for r in roots if r not in global_roots])
    assert len(roots) == 4 + len(groups[1])
    units = [(u, u**4) for u in range(9, 25) if gcd(u, n) == 1]
    pairs += len(units)
    for mixed, group in enumerate(groups):
        count = counts[mixed]
        for u, u4 in units:
            count["CRT residues"] += len(group)
            for r in group:
                p = (u*r) % n
                if not q < p < q2:
                    continue
                count["in p window"] += 1
                A = p**4
                delta = A-u4
                if delta % (q4-1):
                    continue
                k = delta//(q4-1)
                count["integral k"] += 1
                if k > 5000:
                    count["integral k>5000"] += 1
                if gcd(p, q) != 1 or gcd(p, k) != 1:
                    continue
                count["integral and coprime"] += 1
                if k > 5000:
                    count["integral and coprime k>5000"] += 1
                d = u4-k
                T = k*q4
                assert A-T == d
                if k < 2 or d == 0:
                    continue
                M, c = min(A, T), max(A, T)
                P = abs(d)*p*k*q
                R = Fraction(M*M, P**3)
                data = (u, p, q, k, d, M, P)
                record((mixed, "coprime nonzero defect, all k>=2"), R, data)
                if k <= 5000 or isqrt(isqrt(k))**4 == k:
                    continue
                if not is_convergent(p, q, k):
                    continue
                count["eligible convergents k>5000"] += 1
                upper = Fraction(c*c, P**3)
                record((mixed, "eligible, smaller numerator"), R, data)
                record((mixed, "eligible, larger numerator"), upper, data)
                if upper >= 1:
                    print("threshold hit: (u,p,q,k,d,M,P), R, c^2/P^3",
                          data, R, upper, flush=True)
                count["R>1"] += int(R > 1)
                count["c^2/P^3>1"] += int(upper > 1)

print("q count:", 25000, "admissible (q,u) count:", pairs)
for i, label in enumerate(("global", "mixed")):
    print(label, dict(counts[i]))
    for (j, stage), (ratio, data) in best.items():
        if j == i:
            print(label, stage, "best exact ratio:", str(ratio),
                  "(u,p,q,k,d,M,P):", data)
```
