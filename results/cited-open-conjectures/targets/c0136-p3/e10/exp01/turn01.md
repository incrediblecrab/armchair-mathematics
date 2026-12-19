```python
from itertools import product
from math import comb, factorial
from collections import Counter

G = 23
full = (4, 3, 3)
zero, one = (0, 0, 0), (1, 0, 0)

# Exact arithmetic in Z[t]/(t^3+t+1), in the basis (1,t,t^2).
def mul(x, y):
    a, b, c = x
    d, e, f = y
    u, v = b*f + c*e, c*f
    return (a*d-u, a*e+b*d-u-v, a*f+b*e+c*d-v)

def scale(x, k):
    return tuple(k*a for a in x)

def power(x, n, modulus=None):
    r = one
    while n:
        if n & 1:
            r = mul(r, x)
            if modulus:
                r = tuple(a % modulus for a in r)
        x = mul(x, x)
        if modulus:
            x = tuple(a % modulus for a in x)
        n //= 2
    return r

states = sorted((s for s in product(range(5), range(4), range(4))
                 if any(s)), key=sum)
choose = [[comb(m, i) for i in range(m+1)] for m in range(56)]
splits = {}
for s in states:
    entries = []
    for a in product(*(range(i+1) for i in s)):
        b = tuple(i-j for i, j in zip(s, a))
        if not any(a) or not any(b) or a > b:
            continue
        w = comb(s[0], a[0])*comb(s[1], a[1])*comb(s[2], a[2])
        entries.append((a, b, sum(a), w * (1 if a == b else 2)))
    splits[s] = entries

# W(g,B) = 2^(n-1) 24^g (2g+n-1)! s_B^2 F(g,B).
# This scaling clears every division in first KdV, including at the final state.
def evaluate(j, k):
    table = {}
    for state in states:
        a, b, c = state
        n = a+b+c
        s = (a+c*k, b+c*j, c)
        assert any(t % 5 for t in s)
        s3 = power(s, 3)
        row = []
        if n == 1:
            v = one
            for g in range(G+1):
                row.append(scale(v, factorial(2*g)//factorial(g)))
                v = mul(v, s3)
        else:
            pieces = [(table[A], table[B], na, w)
                      for A, B, na, w in splits[state]]
            for g in range(G+1):
                m = 2*g+n-1
                binoms = choose[m-1]
                x = y = z = 0
                for A, B, na, w in pieces:
                    for h in range(g+1):
                        coeff = w*binoms[2*h+na-1]
                        u, v, t = mul(A[h], B[g-h])
                        x += coeff*u
                        y += coeff*v
                        z += coeff*t
                total = mul(s, (x, y, z))
                if g:
                    prev = scale(mul(s3, row[-1]), 2*(m-1))
                    total = tuple(u+v for u, v in zip(total, prev))
                row.append(total)
        assert row[0] == scale(power(s, n-1), 2**(n-1)*factorial(n-1))
        if state == (1, 1, 0):
            assert row[1] == scale(mul(power(s, 2), (1, 1, 1)), 12)
        table[state] = row
    return table[full][G]

def v5(x):
    assert x
    e = 0
    while x % 5 == 0:
        x //= 5
        e += 1
    return e

D = 2**9 * 24**23 * factorial(55)
eD = v5(D)
assert eD == 13
Dunit = D // 5**eD
hist = Counter()
hits = []
for j in range(5):
    valuations, residues, units = [], [], []
    for k in range(5):
        W = evaluate(j, k)
        s = (4+3*k, 3+3*j, 3)
        if W == zero:
            valuation, residue, unit = "infinity", zero, None
        else:
            eW = min(v5(a) for a in W if a)
            valuation = eW-eD
            den = scale(mul(s, s), Dunit % 5)
            inv = power(den, 123, 5)
            assert tuple(a % 5 for a in mul(den, inv)) == one
            unit = tuple(a % 5 for a in mul(tuple(a//5**eW for a in W), inv))
            residue = zero if valuation > -12 else unit if valuation == -12 else "nonintegral"
            if valuation <= -12:
                hits.append((j, k, valuation, unit))
        hist[valuation] += 1
        valuations.append(valuation)
        residues.append(residue)
        units.append(unit)
        if (j, k) == (0, 0):
            print("W(0,0) mod 5^8:", tuple(a % 5**8 for a in W),
                  "Dunit mod 5^8:", Dunit % 5**8)
    print("j =", j, "k = 0..4; v5(F):", valuations,
          "; 5^12 F mod 5:", residues, "; leading units:", units, flush=True)
print("valuation counts:", dict(hist), "hits:", hits)
```
