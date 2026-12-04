```python
from itertools import product
from math import comb

def C2(n):
    return n*(n-1)//2

def C3(n):
    return n*(n-1)*(n-2)//6

def invariants(q, a, b, u, v):
    k = q+1
    N = k*(q*q+1)
    counts = ((N, u), (q*q*(q*q+1), v))
    V = a**3 - N*b**3
    Q = C3(a-1) - N*C3(b)
    for n, w in counts:
        V -= n*(3*(a-k*b)*w*w + 2*q*w**3)
        Q -= n*((a-k*b-1)*C2(w) + 2*q*C3(w+1))
    return V, Q

print("seed (V,-chi):", invariants(2, 6, 2, 0, 1))
assert invariants(2, 6, 2, 0, 1) == (16, 10)

# t=min(u,v), s=abs(u-v), y=b-b_min, z=a-a_min.
# Partition the nonzero lattice points by their first positive slack.
# On each piece use the binomial basis in the remaining free variables
# after translating the first positive slack by 1.
def at(q, side, first, x):
    slacks = [0]*first + list(x)
    slacks[first] += 1
    t, s, y, z = slacks
    u, v = (t+s, t) if side == "u>=v" else (t, t+s)
    b = max((q+1)*u, u+q*v) + y
    a = (q+1)*b - q*t + z
    return invariants(q, a, b, u, v)

# Each invariant has total slack degree <=3 and q-degree <=6 on each piece.
# Its exact Newton coefficient is a mixed forward difference at the origin.
for side in ("u>=v", "v>=u"):
    for first in range(4):
        dim = 4-first
        inds = [i for i in product(range(4), repeat=dim) if sum(i) <= 3]
        coeffs = [[], []]
        for i in inds:
            stencil = [
                (j, (-1)**(sum(i)-sum(j)) *
                 __import__("math").prod(comb(h,k) for h,k in zip(i,j)))
                for j in product(*(range(h+1) for h in i))
            ]
            rows = []
            for q in range(2, 9):
                vals = [(w, at(q, side, first, j)) for j,w in stencil]
                rows.append([sum(w*r[c] for w,r in vals) for c in (0,1)])
            for order in range(7):
                for c in (0,1):
                    coeffs[c].append((rows[0][c], i, order))
                rows = [[b-a for a,b in zip(l,r)] for l,r in zip(rows, rows[1:])]
        print(side, "first positive", "tsyz"[first],
              "base(V,Q)", at(2, side, first, (0,)*dim),
              "coeff count each", len(coeffs[0]))
        for name, cs in zip(("V","Q"), coeffs):
            bad = sorted(c for c in cs if c[0] < 0)
            print(name, "negative", len(bad), "worst", bad[:4])
```
