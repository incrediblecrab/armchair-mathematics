```python
from collections import defaultdict, Counter
from itertools import combinations
from math import gcd, isqrt, comb

def squarediv(n):
    return next(i for i in range(isqrt(n), 0, -1) if n % (i*i) == 0)

def model(u, v):
    h = squarediv(gcd(u, v))
    return (u//(h*h), v//(h*h))

def partners(key):
    u, v = key
    roots = (0, u, u+v)
    for r in (roots[0], roots[2]):
        i, j = (z for z in roots if z != r)
        A, B = 2*r-i-j, (r-i)*(r-j)
        b = isqrt(B)
        if b*b != B:
            continue
        mid = (0, A-2*b, A+2*b)
        for s in mid[1:]:  # kernel distinct from the dual kernel at zero
            i, j = (z for z in mid if z != s)
            C, D = 2*s-i-j, (s-i)*(s-j)
            if D <= 0 or isqrt(D)**2 != D:
                continue
            e = isqrt(D)
            x, y, z = sorted((0, C-2*e, C+2*e))
            dest = model(y-x, z-y)
            if dest != key:
                yield dest, (r, s)

shapes = defaultdict(list)
short = defaultdict(list)
for b, c, d in combinations(range(1,70),3):
    key = model(d*(c-b), b*(d-c))
    shapes[key].append((b,c,d))
    if d <= 17:
        short[key].append((b,c,d))
assert sum(70-d for rows in shapes.values() for _,_,d in rows) == comb(70,4)

edges = [(A,B,k) for A in short for B,k in partners(A) if B in shapes]
print("four-subsets, normalized shapes, models:", comb(70,4), sum(map(len,shapes.values())), len(shapes))
print("short normalized shapes, models:", sum(map(len,short.values())), len(short))
print("directed short-to-indexed paths, source models, target models:",
      len(edges), len({A for A,B,k in edges}), len({B for A,B,k in edges}))
print("untranslated shape-pairs with path multiplicity:",
      sum(len(short[A])*len(shapes[B]) for A,B,k in edges))
print("edge list by model size (A,B,kernel abscissae, #shortA,#allB, example A and B; leading zero omitted):")
for A,B,k in sorted(edges, key=lambda e:(max(sum(e[0]),sum(e[1])),e))[:80]:
    print(A,B,k,len(short[A]),len(shapes[B]),
          min(short[A], key=lambda z:(z[2],z)), min(shapes[B], key=lambda z:(z[2],z)))
def hits(q,a):
    return [(n,isqrt(a+n*q)) for n in range(70) if a+n*q>=0 and isqrt(a+n*q)**2==a+n*q]
print("benchmark",hits(24,1))
```
