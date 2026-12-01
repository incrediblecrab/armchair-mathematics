```python
from functools import cache
from math import comb
from sympy.polys.rings import ring
from sympy.polys.domains import ZZ

R, q, Q = ring("q,Q", ZZ)
one, zero = R.one, R.zero

@cache
def gaussian(n, k, ext):
    if not 0 <= k <= n:
        return zero
    if k == 0 or k == n:
        return one
    z = Q if ext else q
    return gaussian(n-1, k-1, ext) + z**k * gaussian(n-1, k, ext)

@cache
def multiplicity(i, a, s, j, b, t):
    inner = sum(((-1)**e * q**comb(e, 2) * gaussian(a-b, e, False)
                 * gaussian(i-b-e, j-b-e, True)
                 for e in range(min(a-b, j-b)+1)), zero)
    return gaussian(s, t, False) * q**((a-b)*t) * gaussian(a, b, False) * inner

@cache
def flags(i, a, s, mask):
    if mask == 0:
        return one
    r = mask.bit_length()
    lower = mask ^ (1 << (r-1))
    value = zero
    for j in range(max(0, r-s), min(i, r)+1):
        for b in range(min(a, j)+1):
            n = multiplicity(i, a, s, j, b, r-j)
            if n:
                value += n * flags(j, b, r-j, lower)
    return value

f = [flags(5, 5, 6, mask) for mask in range(32)]
assert f[1] == gaussian(5, 1, True) + gaussian(11, 1, False) - gaussian(5, 1, False)
for mask, p in enumerate(f):
    n, expect = 11, one
    for r in range(5, 0, -1):
        if mask & (1 << (r-1)):
            expect *= gaussian(n, r, False)
            n = r
    diagonal = sum((c*q**(i+j) for (i,j),c in p.items()), zero)
    assert diagonal == expect
h = f.copy()
for bit in (1, 2, 4, 8, 16):
    for mask in range(32):
        if mask & bit:
            h[mask] = h[mask] - h[mask ^ bit]
A, B, C = (sum((h[31 ^ S] for S in range(16)
                if S.bit_count() == k and not (S & (S << 1))), zero)
           for k in range(3))

def evalat(p, x, y):
    return sum(int(c)*x**i*y**j for (i,j),c in p.items())

assert [evalat(p, 2, 4) for p in (A,B,C)] == [
    25840142254080, 240164882869248, 195603071190624]

# Return coefficients of v^j, each as a list in ascending powers of u,
# after Q=q^2+v and q=2+u, in that order.
def shifted(p):
    rows = [{} for j in range(max(j for i,j in p)+1)]
    for (i,j), c in p.items():
        for k in range(j+1):
            e = i + 2*(j-k)
            rows[k][e] = rows[k].get(e, 0) + int(c)*comb(j,k)
    return [[sum(c*comb(e,l)*2**(e-l) for e,c in row.items() if e >= l)
             for l in range(max(row)+1)] if row else [] for row in rows]

def describe(label, p):
    rows = shifted(p)
    for x,y in [(2,4), (3,27), (7,55)]:
        assert sum(c*(x-2)**i*(y-x*x)**j for j,row in enumerate(rows)
                   for i,c in enumerate(row)) == evalat(p,x,y)
    neg = [(i,j,c) for j,row in enumerate(rows) for i,c in enumerate(row) if c < 0]
    nonzero = [c for row in rows for c in row if c]
    print(label, "raw bidegrees", tuple(map(max, zip(*p.keys()))),
          "shifted nonzero terms", len(nonzero), "negative terms", len(neg),
          "minimum nonzero coefficient", min(nonzero),
          "constant", rows[0][0], flush=True)
    if neg:
        print("first negative (u degree,v degree,coeff)", neg[0], flush=True)
    return rows

for label,p in zip("ABC", (A,B,C)):
    describe(label,p)
BB, AC = B*B, A*C
rows = describe("D=B^2-4AC", BB-4*AC)
print("D: [degree in u, sign of smallest coefficient] by ascending v degree",
      [(len(row)-1, (min(row)>0)-(min(row)<0)) if row else None for row in rows])
for factor in (8, 10):
    describe(f"B^2-{factor}AC", BB-factor*AC)
```
