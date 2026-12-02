```python
from fractions import Fraction
from itertools import accumulate, combinations
from math import comb, factorial, prod

cells = [(i, j) for i in range(5) for j in range(i, 5)]
bit = {c: 1 << k for k, c in enumerate(cells)}
pred = [bit.get((i-1, j), 0) | bit.get((i, j-1), 0) for i, j in cells]
ideals = [s for s in range(1 << 15)
          if all(not (s >> k & 1) or (s & p) == p for k, p in enumerate(pred))]
assert len(ideals) == 32
below = [[i for i, a in enumerate(ideals) if (a & b) == a] for b in ideals]
above = [[i for i, b in enumerate(ideals) if (a & b) == a] for a in ideals]
has_z = [i for i, s in enumerate(ideals) if s & bit[0, 4]]
forward = [[int(s == 0) for s in ideals]]
backward = [[int(s == (1 << 15)-1) for s in ideals]]
for _ in range(46):
    forward.append([sum(forward[-1][i] for i in ix) for ix in below])
    backward.append([sum(backward[-1][i] for i in ix) for ix in above])

cap = {}
for t in range(1, 47):
    H = [sum(forward[u][i]*backward[t-u][i] for i in has_z) for u in range(t+1)]
    cap[t] = [b-a for a, b in zip(H, H[1:])]
    assert H[0] == 0 and min(cap[t]) > 0
    assert H[-1] == prod(Fraction(t+i+j-2, i+j-1)
                         for i in range(1, 6) for j in range(i, 6))

def count(t, w):
    v = [1]*t
    for width in w:  # top to bottom; each down step enters the next row
        for _ in range(width-1):
            v = list(accumulate(reversed(v)))[::-1]
        v = list(accumulate(v))
    return sum(a*b for a, b in zip(v, cap[t]))

def shape(w):
    r = len(w)
    rows = [(i, r+5) for i in range(r+1, r+6)]
    for width in reversed(w):
        a = rows[0][1]
        rows.insert(0, (a, a+width-1))
    lam = tuple(b-i+1 for i, (a,b) in enumerate(rows, 1))
    mu = tuple(a-i for i, (a,b) in enumerate(rows, 1) if a > i)
    assert all(x > y for p in (lam, mu) for x,y in zip(p, p[1:]))
    assert sum(lam)-sum(mu) == 15+sum(w)
    return rows, lam, mu

def two_labels(rows):
    # State p is the number of initial 1s in the preceding row.
    a,b = rows[0]
    v = [1]*(b-a+2)
    for A,B in rows[1:]:
        v = [sum(n for p,n in enumerate(v)
                 if max(a+p, A) > min(b, B, A+q-1)) for q in range(B-A+2)]
        a,b = A,B
    return sum(v)

for r in (4, 6, 8, 10):
    m = 15+3*r
    denom = factorial(m)
    basis = []
    p = [1]
    for k in range(m+1):
        basis.append([x*(denom//factorial(k)) for x in p])
        p = [a-k*b for a,b in zip([0]+p, p+[0])]
    linear = {}
    positive = zero = negative = 0
    witness = None
    for wide in combinations(range(r), r//2):
        w = tuple(4 if i in wide else 2 for i in range(r))
        rows, lam, mu = shape(w)
        vals = [0]+[count(t,w) for t in range(1, m+2)]
        assert vals[1] == 1 and vals[2] == two_labels(rows)
        dif = []
        while len(vals) > 1:
            dif.append(vals[0])
            vals = [b-a for a,b in zip(vals, vals[1:])]
        assert vals == [0] and len(dif) == m+1 and dif[-1] > 0
        # F(t) = sum_k dif[k] * binom(t,k); c is the coefficient vector of m! F.
        c = [sum(dif[k]*basis[k][j] for k in range(j, m+1)) for j in range(m+1)]
        L = sum(Fraction((-1)**(k-1)*dif[k], k) for k in range(1, m+1))
        assert Fraction(c[1], denom) == L and sum(c) == denom and c[0] == 0
        linear[w] = L
        positive += sum(x > 0 for x in c[1:])
        zero += c[1:].count(0)
        negative += sum(x < 0 for x in c[1:])
        if min(c) < 0 and witness is None:
            j = next(j for j,x in enumerate(c) if x < 0)
            witness = (w, lam, mu, j, str(Fraction(c[j], denom)), dif)
    lo = min(linear.values())
    wins = [w for w,L in linear.items() if L == lo]
    assert len(linear) == comb(r, r//2)
    print("r, area, words:", r, m, len(linear))
    print("linear min:", lo, "max:", max(linear.values()), "distinct:", len(set(linear.values())))
    print("minimizers (top to bottom):", "all" if len(wins) == len(linear) else wins,
          "first:", wins[0])
    print("positive, zero, negative coefficients in degrees 1..m:", positive, zero, negative)
    if witness:
        print("certificate (word, lambda, mu, degree, coefficient, forward differences):", witness)
```
