```python
from math import comb
from functools import cache
from sympy.polys.rings import ring
from sympy.polys.domains import QQ

A, u, v = ring("u,v", QQ)
O, I = A.zero, A.one

@cache
def gaussian(h, k, which):
    if k < 0 or k > h:
        return O
    if k == 0 or k == h:
        return I
    t = 2 + (u if which == "q" else v)
    return gaussian(h-1, k-1, which) + t**k * gaussian(h-1, k, which)

@cache
def choose_n(k):
    z = I
    for j in range(k):
        z = (z * (4 + v - j)).quo_ground(j+1)
    return z

def cubic(family):
    # F = B^{-1}, B_ab = (-1)^d (1+x+...+x^d).
    # At the new top, H = F D with D_ab = (-x)^d.
    F = {}
    for r in range(8):
        if r == 7:
            types = [(4, None)]
        else:
            types = [(i, r-i) for i in range(min(r, 4)+1)
                     if family == "free" or r-i <= 4]
        for i, j in types:
            if r == 0:
                F[0, 0] = [I]
                continue
            top = j is None
            row = [O for _ in range(r if top else r+1)]
            for (a, b), src in F.items():
                d = r - a - b
                if d <= 0 or a > i or (not top and b > j):
                    continue
                count = gaussian(i, a, "q")
                if family == "PG":
                    count *= gaussian(4 if top else j, b, "s")
                elif family == "uniform" and (top or j == 4):
                    count *= I if b == 4 else choose_n(b)
                elif top:
                    count *= choose_n(b)
                else:
                    count *= comb(j, b)
                weight = -count if d % 2 == 0 else count
                for m, f in enumerate(src):
                    term = weight * f
                    # At the top the x^d term cancels against F D.
                    for e in range(d if top else d+1):
                        row[m+e] += term
            if top:
                assert row == row[::-1]
                rest = row.copy()
                g = []
                for k in range(4):
                    g.append(rest[k])
                    for l in range(7-2*k):
                        rest[k+l] -= g[k] * comb(6-2*k, l)
                assert not any(rest)
                return g
            F[i, j] = row

def disc(a, b, c, d):
    return b*b*c*c - 4*a*c**3 - 4*b**3*d - 27*a*a*d*d + 18*a*b*c*d

def ev(p, U, V):
    return sum(c * U**i * V**j for (i,j), c in p.items())

for family in ("PG", "uniform", "free"):
    g = cubic(family)
    delta = disc(*g)
    print("\n", family, "variables: u=q-2, v=second parameter minus", 2 if family=="PG" else 4)
    for name,p in zip(("g0","g1","g2","g3","disc"), [*g, delta]):
        neg = sorted((m,str(c)) for m,c in p.items() if c < 0)
        print(name, "bidegrees", tuple(max(m[k] for m in p) for k in (0,1)),
              "terms", len(p), "negative coeffs", len(neg),
              "constant", str(p.get((0,0), 0)), "first negatives", neg[:3])
    if any(c < 0 for c in delta.values()):
        Q = [2,3,4,5,7,8,11,16,25,32,64,256,1024,2**20,2**50]
        V = Q if family=="PG" else [4,5,6,7,8,10,16,32,64,256,1024,10**5,10**12]
        for q in Q:
            for z in V:
                vals = [ev(p, q-2, z-(2 if family=="PG" else 4)) for p in g]
                D = disc(*vals)
                if D < 0:
                    print("COUNTEREXAMPLE:", family, q, z, "R descending", list(map(str,vals)), "disc", str(D))
                    break
            else:
                continue
            break
        else:
            print("No negative discriminant on grid")
```
