```python
from fractions import Fraction
from math import comb, factorial
from itertools import product

T = 71  # Largest degree is 70; keep one extra evaluation.

def pin_caps(cells, mark):
    cells = sorted(cells)
    bit = {c: 1 << k for k, c in enumerate(cells)}
    ideals = [0]
    edges = []
    for c in cells:
        i, j = c
        pred = bit.get((i-1, j), 0) | bit.get((i, j-1), 0)
        ideals += [m | bit[c] for m in ideals if m & pred == pred]
    index = {m: k for k, m in enumerate(ideals)}
    for c in cells:
        edges.append([(index[m ^ bit[c]], k) for k, m in enumerate(ideals)
                      if m & bit[c] and (m ^ bit[c]) in index])

    # The unique increasing-bit path from J to I adds I\J in cell order.
    # Thus one pass over the edge groups computes the containment zeta sum.
    down = [[int(m == 0) for m in ideals]]
    up = [[int(m == (1 << len(cells)) - 1) for m in ideals]]
    for t in range(1, T+1):
        d, u = down[-1].copy(), up[-1].copy()
        for group in edges:
            for lo, hi in group:
                d[hi] += d[lo]
        for group in reversed(edges):
            for lo, hi in group:
                u[lo] += u[hi]
        down.append(d)
        up.append(u)

    marked = [k for k, m in enumerate(ideals) if m & bit[mark]]
    full = index[(1 << len(cells)) - 1]
    caps = []
    for t in range(T+1):
        row = []
        for s in range(t+1):
            d, u = down[s], up[t-s]
            row.append(sum(d[k] * u[k] for k in marked))
        assert row[0] == 0 and row[-1] == down[t][full] == up[t][index[0]]
        assert all(x <= y for x, y in zip(row, row[1:]))
        caps.append(row)
    return caps

def interpolate(vals, n):
    # Return n! times the monomial coefficient vector, lowest degree first.
    den = factorial(n)
    diffs = vals[:n+1]
    basis = [1]
    out = [0]*(n+1)
    for k in range(n+1):
        scale = diffs[0] * (den // factorial(k))
        for j, b in enumerate(basis):
            out[j] += scale*b
        diffs = [b-a for a, b in zip(diffs, diffs[1:])]
        basis = [a-k*b for a, b in zip([0]+basis, basis+[0])]
    assert out[0] == 0 and out[-1] > 0 and sum(out) == den
    assert sum(c*(n+1)**i for i, c in enumerate(out)) == den*vals[n+1]
    return out, den

rect = {(p,q): pin_caps(product(range(p), range(q)), (p-1,0))
        for p,q in product(range(2,6), repeat=2)}
stair = {r: pin_caps(((i,j) for i in range(r) for j in range(i,r)), (0,r-1))
         for r in range(3,10)}

first = None
linear = []
signs = [0,0,0]  # negative, zero, positive; excludes constant terms
by_r = {r: 0 for r in stair}
for p,q,r in product(range(2,6), range(2,6), range(3,10)):
    A, B = rect[p,q], stair[r]
    n = p*q + r*(r+1)//2
    vals = [sum(A[t][v]*(B[t][v]-B[t][v-1]) for v in range(1,t+1))
            for t in range(n+2)]
    # At t=2 discard exactly the pairs of ideals missing a but containing b.
    assert vals[2] == comb(p+q,p)*2**r - comb(p+q-1,p-1)*2**(r-1)
    c, den = interpolate(vals, n)
    linear.append((Fraction(c[1],den), (p,q,r)))
    for x in c[1:]:
        signs[1+(x>0)-(x<0)] += 1
    neg = [j for j,x in enumerate(c) if x < 0]
    if neg:
        by_r[r] += 1
        if first is None:
            k = neg[0]
            C = p+r
            lam = tuple(C+q-i if i<=p else C+1-i for i in range(1,C+1))
            mu = tuple(C-i for i in range(1,p+1))
            first = (p,q,r,k,Fraction(c[k],den),lam,mu,vals[:n+1])
    if (p,q,r) in ((2,2,3),(5,5,9)):
        print("sample (p,q,r), degree, F(0..3), linear, leading:",
              (p,q,r), n, vals[:4], Fraction(c[1],den), Fraction(c[-1],den))
        if (p,q,r) == (2,2,3):
            print("smallest shape: N! times coefficients, ascending:", c)
print("shapes:", len(linear), "nonconstant coefficient signs (-,0,+):", signs)
print("shapes with a negative coefficient by r:", by_r)
print("minimum and maximum linear coefficients with parameters:", min(linear), max(linear))
print("first negative (p,q,r,degree,coefficient,lambda,mu,F(0..N)):", first)
```
