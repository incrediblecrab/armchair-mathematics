```python
from sympy.polys.rings import ring
from sympy import ZZ

R, s, t = ring("s,t", ZZ)
p = 2 + s
w = 1 + t
wm = 1 + (p - 1)*t  # m = wm/w interpolates from 1 to p-1

Q = {(0, 0): R.one}
def q(n, j):
    return Q.get((n, j), R.zero)

for n in range(1, 8):
    for j in range(n + 1):
        Q[n, j] = q(n-1, j-1) + p**j * q(n-1, j)

def disc(g):
    if len(g) == 3:
        a, b, c = g
        return b*b - 4*a*c
    a, b, c, d = g
    return b*b*c*c - 4*a*c**3 - 4*b**3*d - 27*a*a*d*d + 18*a*b*c*d

def gamma(r):
    # All flag counts are multiplied by w, including the empty flag.
    N = [w*q(r,j) - wm*q(r-1,j-1) + (wm-w)*q(r-2,j-2)
         for j in range(r)]
    size = 1 << (r-1)
    h = [w]
    for mask in range(1, size):
        T = [j for j in range(1, r) if mask & (1 << (j-1))]
        f = N[T[-1]]
        for i, j in zip(T, T[1:]):
            f = f*q(j,i)
        h.append(f)
    for i in range(r-1):
        bit = 1 << i
        for mask in range(size):
            if mask & bit:
                h[mask] = h[mask] - h[mask ^ bit]
    g = [R.zero for _ in range((r-1)//2 + 1)]
    for S in range(size):
        if not (S & 1 or S & (S << 1)):
            k = S.bit_count()
            g[k] = g[k] + h[(size-1) ^ S]
    return g

def val(F, a, b):
    return sum(int(c)*a**i*b**j for (i,j), c in F.items())

for r in (6, 7):
    g = gamma(r)
    D = disc(g)
    print("rank", r, "gamma(p=2,m=1)", [val(f,0,0) for f in g],
          "disc", val(D,0,0))
    print("gamma coefficient minima", [int(min(f.values())) for f in g])
    print("disc of reciprocal gamma after clearing w; rows by t-degree:")
    for j in range(max(j for i,j in D) + 1):
        row = {i:int(c) for (i,k),c in D.items() if k == j}
        print("t-degree", j, "s-degree", max(row), "constant", row.get(0,0),
              "minimum incl. gaps", min(row.get(i,0) for i in range(max(row)+1)),
              "negative powers of s", [i for i in sorted(row) if row[i] < 0])
```
