```python
from itertools import combinations, product
from collections import Counter
from math import gcd

O, A, B = (0,0), (1,0), (0,1)
def add(x,y): return (x[0]+y[0], x[1]+y[1])
def sub(x,y): return (x[0]-y[0], x[1]-y[1])
def neg(x): return (-x[0], -x[1])
def det(x,y): return x[0]*y[1]-x[1]*y[0]
def norm(x): return max(abs(x[0]), abs(x[1]), abs(sum(x)))
P = ((A,B), (neg(A),sub(B,A)), (neg(B),sub(A,B)))
D = tuple(x for pair in P for x in pair)
short = [(i,j) for i in range(-3,4) for j in range(-3,4)
         if (i,j) > O and norm((i,j)) <= 3]
print("short relations up to sign:", len(short),
      "max absolute determinant:", max(abs(det(r,s)) for r,s in combinations(short,2)))

# If two short relations are noncollinear then the generated subgroup
# order divides their determinant. Otherwise all short equalities can be
# tested in Z^2 or Z^2/<r>, using the least positive relation on the line.
def template(r):
    def eq(x,y):
        z = sub(x,y)
        assert norm(z) <= 3
        if r is None: return z == O
        return det(r,z) == 0 and (z[0] % r[0] == 0 if r[0] else z[1] % r[1] == 0)
    if any(eq(x,O) for x in D): return "not a triple"
    deg = sum(not any(eq(x,y) for y in D[:i]) for i,x in enumerate(D))
    good = []
    for i,j in combinations(range(3),2):
        seeds = []
        for x in P[i]+P[j]:
            if not any(eq(x,y) for y in seeds): seeds.append(x)
        if len(seeds) == 2: continue  # duplicate root translate
        def in_seeds(x): return any(eq(x,y) for y in seeds)
        if any(in_seeds(add(x,A)) and in_seeds(add(x,B)) for x in seeds): continue
        adj = [(h,k) for h,k in combinations(range(len(seeds)),2)
               if any(eq(add(seeds[h],d),seeds[k]) for d in D)]
        for rest in product((1,2,3), repeat=len(seeds)-2):
            c = (1,2)+rest
            if all(c[h] != c[k] for h,k in adj):
                good.append((i,j,c))
                break
    return (deg, len(good), good[0] if good else None)

print("template: (degree, number of plantable pairs, first (pair indices, seed labels))")
for r in [None]+short: print(r, template(r))

def residual(n,a,b):
    edges = sorted({tuple(sorted((t,(t+a)%n,(t+b)%n))) for t in range(n)})
    c = [0]*n
    def search(x):
        if x == n: return tuple(c)
        for v in range(1,8):
            c[x] = v
            for e in edges:
                z = [c[y] for y in e if c[y]]
                if len(set(z)) != len(z) or (len(z)==3 and z[0]^z[1]^z[2]==0):
                    break
            else:
                sol = search(x+1)
                if sol is not None: return sol
        c[x] = 0
    cols = search(0)
    if cols is None: return None
    words = [sum((((u & v).bit_count()%2)<<j) for j,v in enumerate(cols)) for u in range(8)]
    shifts = [sum(1<<j for j in e) for e in edges]
    assert all(len({w & e for w in words}) == 8 for e in shifts)
    return dict(columns=cols, row_space=words, translate_masks=shifts)
for n,a,b in [(3,1,2),(4,1,2),(7,1,3)]:
    print("residual certificate", (n,a,b), residual(n,a,b))
```
