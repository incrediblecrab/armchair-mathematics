```python
from collections import defaultdict
from functools import cache
from fractions import Fraction
from math import gcd, prod
from sympy import divisors, mobius, totient

N = 32
K = N // 2
cap = (1 << (K + 1)) - 1
fields = (2, 3, 4, 5, 7, 8, 9, 11, 13, 16)
target = Fraction(89, 325)
div = {j: tuple(map(int, divisors(j))) for j in range(1, N + 1)}
mu = {j: int(mobius(j)) for j in range(1, N + 1)}

@cache
def extend(mask, j, d):
    result = mask
    for s in range(d, min(j, K) + 1, d):
        result |= mask << s
    return result & cap

def grassmannians(q):
    M = [1]
    for n in range(1, N + 1):
        M.append(n * (q**n - 1) * M[-1])
    numer = {(n, k): 0 for n in range(6, N + 1)
                       for k in range(3, n // 2 + 1)}
    for r in div[q - 1]:
        phi = int(totient(r))
        D = [{1: 1}]
        for n in range(1, N + 1):
            row = defaultdict(int)
            if n % r == 0:
                for j in range(r, n + 1, r):
                    scale, rem = divmod(M[n], n * M[n-j] * (q**j - 1))
                    assert rem == 0
                    for d in div[j]:
                        # Character sum over elements of exact field degree d.
                        a = sum(mu[d//e] * (q**e - 1) for e in div[d]
                                if (j//e) % r == 0)
                        if a:
                            w = scale * a
                            for mask, weight in D[n-j].items():
                                row[extend(mask, j, d)] += weight * w
            row = {m: w for m, w in row.items() if w}
            assert sum(row.values()) == (M[n] if r == 1 else 0)
            D.append(row)
            for k in range(3, n // 2 + 1):
                numer[n, k] += phi * sum(w for m, w in row.items()
                                        if not (m & (1 << k)))
    out = {}
    for (n, k), a in numer.items():
        delta = Fraction(a, M[n])
        sl_order = q**(n*(n-1)//2) * prod(q**i-1 for i in range(2,n+1))
        assert (sl_order // gcd(n,q-1)) % delta.denominator == 0
        out[n, k] = delta
    return out

rows = {}
for q in fields:
    g = grassmannians(q)
    rows.update({(n,k,q): x for (n,k), x in g.items()})
    n, k = min(g, key=g.get)
    print("q, minimizing (n,k), exact minimum:", q, (n,k), g[n,k], flush=True)

for label, pred in (("all", lambda n,k: True),
                    ("thin: k/n <= 1/5", lambda n,k: 5*k <= n),
                    ("balanced: k/n >= 1/3", lambda n,k: 3*k >= n)):
    keys = [t for t in rows if pred(t[0],t[1])]
    t = min(keys, key=rows.get)
    print(label, "cases", len(keys), "minimizer (n,k,q)", t,
          "delta", rows[t], "gap", rows[t]-target)
print("violations:", [(t,str(x)) for t,x in rows.items() if x < target])
print("exceptions to q=2 minimizing at fixed (n,k):",
      [(n,k) for n,k,q in rows if q==2 and
       rows[n,k,2] > min(rows[n,k,u] for u in fields)])
print("exceptions to k=3 minimizing at fixed (n,q):",
      [(n,q) for n,k,q in rows if k==3 and
       rows[n,3,q] > min(rows[n,i,q] for i in range(3,n//2+1))])
```
