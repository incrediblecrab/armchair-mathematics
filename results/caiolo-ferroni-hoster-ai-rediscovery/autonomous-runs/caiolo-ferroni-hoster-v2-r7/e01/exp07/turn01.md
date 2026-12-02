```python
from math import comb
from collections import Counter

def gamma(m, q):
    types = [[(0, 0)]] + [
        [(r-c, c) for c in range(3) if 1 <= r-c <= m]
        for r in range(1, 7)
    ]
    def extensions(a, c, b, d):
        if b < a or d < c:
            return 0
        directions = q+1 if (c, d) == (0, 1) else 1
        return comb(m-a, b-a) * directions * q**((2-d)*(b-a))
    trans = {(s, r): [[extensions(a,c,b,d) for a,c in types[s]]
                      for b,d in types[r]]
             for r in range(1, 7) for s in range(r)}
    # Flag counts, grouped by the type of the last proper flat.
    ends, h = [[1]], [1]
    for mask in range(1, 64):
        r = mask.bit_length()
        prev = mask ^ (1 << (r-1))
        v = [sum(n*z for n,z in zip(row, ends[prev]))
             for row in trans[prev.bit_length(), r]]
        ends.append(v)
        h.append(sum(v))
    for bit in (1, 2, 4, 8, 16, 32):
        for mask in range(64):
            if mask & bit:
                h[mask] -= h[mask ^ bit]
    # Theorem 4.9: stable subsets of ranks 1,...,5; complement in 1,...,6.
    g = [0]*4
    for s in range(32):
        if not (s & (s << 1)):
            g[s.bit_count()] += h[63 ^ s]
    return tuple(g)

def disc(g):
    d,c,b,a = g
    return b*b*c*c - 4*a*c**3 - 4*b**3*d - 27*a*a*d*d + 18*a*b*c*d

def differences(v):
    first = []
    while v:
        first.append(v[0])
        v = [b-a for a,b in zip(v, v[1:])]
    return first

def newton_table(grid):
    along_q = [differences(row) for row in grid]
    return list(zip(*(differences(list(col)) for col in zip(*along_q))))

# Each flag uses at most b<=6 pages, hence degree <=6 in m.
# Its degree in q is <=2b plus at most one q+1 factor. If that
# factor occurs then b<=5, so every flag has degree <=12 in q.
# Take an extra row and column beyond both discriminant degree bounds.
ms, qs = range(5, 31), range(2, 52)
G = [[gamma(m,q) for q in qs] for m in ms]
D = [[disc(g) for g in row] for row in G]

g = G[0][0]
H = [sum(g[k]*comb(6-2*k, j-k) for k in range(4)
         if 0 <= j-k <= 6-2*k) for j in range(7)]
print("m=5 q=2: gamma, H (ascending), discriminant:", g, H, D[0][0])
print("grid nonpositive discriminants:",
      [(m,q,D[i][j]) for i,m in enumerate(ms) for j,q in enumerate(qs)
       if D[i][j] <= 0][:20])

# For integer parameters each binomial in the Newton expansion
# C(m-5,i) C(q-2,j) is nonnegative, including on both infinite tails.
for label, grid, dm, dq in [
    ("gamma"+str(k), [[g[k] for g in row] for row in G], 6, 12)
    for k in range(4)
] + [("discriminant", D, 24, 48)]:
    N = newton_table(grid)
    assert all(v == 0 for i,row in enumerate(N) for j,v in enumerate(row)
               if i > dm or j > dq)
    coeff = [(i,j,N[i][j]) for i in range(dm+1) for j in range(dq+1)]
    signs = Counter((v>0)-(v<0) for i,j,v in coeff)
    print(label, "Newton signs", dict(signs), "constant", N[0][0],
          "first negative indices", [(i,j) for i,j,v in coeff if v<0][:15])
```
