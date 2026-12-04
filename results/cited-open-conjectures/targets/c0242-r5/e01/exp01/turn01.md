```python
from collections import Counter
from math import comb, isqrt

p = 8191
assert all(p % d for d in range(2, isqrt(p) + 1))
n, h, M = p + 3, (p + 3) // 2, (p - 1) // 30

# x^(-r)(1-x)^(2r), folded modulo x^M-1 using exact binomial coefficients.
r = h - 2
base = [0] * M
w = 1
for j in range(2*r + 1):
    base[(j-r) % M] += w
    w = -w * (2*r-j) // (j+1)

def step(row):
    return [row[a-1] - 2*x + row[(a+1) % len(row)]
            for a, x in enumerate(row)]

def search(V, modulus=None):
    red = (lambda x: x) if modulus is None else (lambda x: x % modulus)
    scalar, vector, example = Counter(), Counter(), {}
    first_hits = both_hits = 0
    witness = None
    # At split c, the tables contain precisely the left pairs a < b < c.
    for c in range(5, max(V)):
        b = c - 1
        for a in range(3, b):
            key = (red(V[a][0] + V[b][0]), red(V[a][1] + V[b][1]))
            scalar[key[0]] += 1
            vector[key] += 1
            example.setdefault(key, (a, b))
        for d in range(c+1, max(V)+1):
            key = (red(-V[c][0] - V[d][0]), red(-V[c][1] - V[d][1]))
            first_hits += scalar[key[0]]
            both_hits += vector[key]
            if witness is None and key in example:
                witness = example[key] + (c, d)
    return first_hits, both_hits, witness

for m in [91] + [m for m in range(13, M+1, 2) if M % m == 0 and m != 91]:
    t = M // m
    low = [sum(base[a::m]) for a in range(m)]
    mid = step(low)
    top = step(mid)
    V = {a: (top[a], mid[a]) for a in range(3, (m-1)//2+1)}
    assert all(top[a] % p == mid[a] % p == 0 and low[a] % p == 30*t % p for a in V)
    exact = search(V)
    print(f"m={m} t={t} n={n} pairs={comb(len(V),2)} profiles={comb(len(V),4)}")
    print("  (top zero, both zero): mod p^2 =", search(V, p*p)[:2],
          " over integers =", exact[:2], " next centered difference mod p =", 240*t % p)
    if exact[2] is not None:
        A = exact[2]
        residues = {s*a % m for a in A for s in (-1, 1)}
        moments = [0]*5
        w = 1
        for k in range(n+1):
            if (k-h) % m in residues:
                for j in range(5):
                    moments[j] += w * k**j
            w = -w * (n-k) // (k+1)
        assert moments[:4] == [0]*4 and moments[4] != 0
        print("  COUNTEREXAMPLE radii =", A, "paper moments 0..3 =", moments[:4],
              "moment 4 mod p^2 =", moments[4] % (p*p))
```
