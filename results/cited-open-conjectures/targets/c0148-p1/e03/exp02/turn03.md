```python
from collections import Counter
from math import comb

# Each of the four hook-content terms in K has six nonconstant-width
# boxes. Thus (1-q)^6 K = sum w[A,B] q^(Ar+B).
terms = (
    (1, (0,0), (2,), ((3,0),(3,-3),(6,-3),(5,-2),(5,-1),(5,0))),
    (-1, (2,-1), (2,2,3), ((3,-2),(3,-2),(6,-4),(1,0),(5,-2),(5,0))),
    (1, (4,-3), (3,2), ((3,-2),(3,-1),(1,0),(1,1),(6,-3),(5,0))),
    (1, (4,-1), (3,4), ((3,-2),(3,-1),(1,0),(1,-1),(6,-5),(5,-2))),
)
w = Counter()
for sign, delay, small, large in terms:
    v = Counter({delay: sign})
    for width in small:
        u = Counter()
        for (A,B),c in v.items():
            for i in range(width):
                u[A,B+i] += c
        v = u
    for a,b in large:
        u = v.copy()
        for (A,B),c in v.items():
            u[A+a,B+b] -= c
        v = u
    w.update(v)
items = [(A,B,c) for (A,B),c in sorted(w.items()) if c]
H = 1 + max(abs(B) for A,B,c in items)
def coeff(r,j):
    return sum(c*comb(j-A*r-B+5,5) for A,B,c in items if j >= A*r+B)

print("Numerator terms, intercept range, H:", len(items),
      (min(B for A,B,c in items),max(B for A,B,c in items)),H)
assert [coeff(3,j) for j in (0,5,9,33)] == [1,377,2824,43752]
assert coeff(250,499) == 528687593824

# Palindromicity reduces the support to 0 <= j < 14r. Write j=sr+h.
# For r>=2H, terms with A<s always contribute, and terms with A>s+1
# never do. A=s and A=s+1 depend only on distances to the strip edges.
# On each region below the active set is therefore constant and the
# coefficient is a polynomial of total degree <=5.
def diffs(v):
    out = []
    while v:
        out.append(v[0])
        v = [y-x for x,y in zip(v,v[1:])]
    return out

bad = []
mins = {}
counts = Counter()
def record(kind,s,h,i,j,n):
    counts[kind] += 1
    if n < 0:
        bad.append((kind,s,h,i,j,n))
    if kind not in mins or n < mins[kind]:
        mins[kind] = n

small_min = None
small_count = 0
for r in range(3,2*H):
    for j in range((27*r-14)//2+1):
        c = coeff(r,j)
        small_count += 1
        small_min = c if small_min is None else min(small_min,c)
print("Finite base r=3..%d, half-support positions, minimum:" % (2*H-1),
      small_count,small_min)

for s in range(14):
    for h in range(H):
        for kind in ("left","right"):
            v = []
            for z in range(6):
                r = 2*H+z
                j = s*r + (h if kind=="left" else r-1-h)
                v.append(coeff(r,j))
            for i,n in enumerate(diffs(v)):
                record(kind,s,h,i,0,n)
    # Interior h=H+x, r-1-h=H+y. Newton coefficients in
    # binom(x,i) binom(y,j) certify every x,y>=0 if all nonnegative.
    grid = []
    for x in range(6):
        row = []
        for y in range(6):
            r = 2*H+1+x+y
            row.append(coeff(r,s*r+H+x))
        grid.append(diffs(row))
    for j in range(6):
        for i,n in enumerate(diffs([row[j] for row in grid])):
            if i+j > 5:
                assert n == 0
            else:
                record("interior",s,None,i,j,n)

print("Newton coefficients checked:",dict(counts))
print("Minimum by region:",mins)
print("Negative Newton coefficients (auxiliary only):",len(bad),bad[:12])
```
