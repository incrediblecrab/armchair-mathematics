```python
from itertools import product
from math import comb, lcm
import sympy as sp

t = sp.symbols("t")
classes = [(1, 1, 1), (2, 1), (3,)]
F = []
for cycles in classes:
    r = lcm(*cycles)
    p = len(cycles) + 2
    counts = []
    # At (w,k), the x-section is -a*Delta_2 + [0,a]*(1,1,1),
    # a=(k-w)/2. Thus x=b*(1,1,1)-c with sum(c)=a, c>=0.
    for k in range(r*p):
        n = 0
        for vals in product(range(-k, k+1), repeat=len(cycles)):
            sx = sum(d*v for d, v in zip(cycles, vals))
            for w in range(-k, k+1):
                q = k-w
                B = 2*sx+q  # 6*b
                n += 0 <= B <= 3*q and 6*max(vals) <= B
        counts.append(n)
    # Period divides r and degree is at most p-1, so the numerator
    # over (1-t**r)**p has degree < r*p. These counts determine it exactly.
    H = sum(t**k * sum((-1)**i * comb(p,i) * counts[k-r*i]
                       for i in range(k//r+1)) for k in range(r*p))
    det = sp.prod(1-t**d for d in (*cycles, 1, 1))
    f = sp.Poly(sp.cancel(det*H/(1-t**r)**p), t, domain=sp.ZZ)
    F.append(f)
    print("seed cycles", cycles, "fixed counts", counts,
          "numerator coefficients", [f.nth(i) for i in range(5)])

def determinant(perm):
    seen = set()
    lengths = []
    for i in range(len(perm)):
        if i not in seen:
            v, d = i, 0
            while v not in seen:
                seen.add(v)
                v, d = perm[v], d+1
            lengths.append(d)
    return sp.Poly(sp.prod(1-t**d for d in lengths), t)

for s in [(0,1,2,3,4), (1,0,2,3,4), (1,2,0,3,4)]:
    ds = determinant(s).as_expr()
    for j in range(5):
        g = [5*((b+j)%5) + s[i] for b in range(5) for i in range(5)]
        expected = ds**5 if j == 0 else ds.subs(t,t**5)
        assert determinant(g) == sp.Poly(expected,t)

def D(x,y,w):
    nums = (x+3*y+2*w, x-3*y+2*w, x-w)
    ds = (6,6,3)
    assert all(n%d == 0 for n,d in zip(nums,ds))
    return tuple(n//d for n,d in zip(nums,ds))

# At j=0 the five cone points are independent; at j!=0 one s**5-fixed
# cone point determines the tuple, at five times its height.
A = [f**5 for f in F]
B = [sp.Poly(f.as_expr().subs(t,t**5),t) for f in F]
for weight in (4,-1):
    rows = []
    for k in range(21):
        u = D(*(f.nth(k) for f in A))
        v = D(*(f.nth(k) for f in B))
        nums = [a+weight*b for a,b in zip(u,v)]
        assert all(n%5 == 0 for n in nums)
        rows.append(tuple(n//5 for n in nums))
    assert rows == rows[::-1]
    print("C5 character", "trivial" if weight==4 else "each nontrivial",
          "degrees 0..10:", rows[:11],
          "minima in degrees 2..18:", tuple(map(min,zip(*rows[2:19]))))

traces = tuple(f.eval(1) for f in B)
print("Twisted traces at t=1:", traces,
      "forced S3 multiplicities on the C5-fixed set:", D(*traces))
```
