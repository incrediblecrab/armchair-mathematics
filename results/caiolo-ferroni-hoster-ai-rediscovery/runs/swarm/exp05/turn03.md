```python
from functools import cache
from fractions import Fraction
from math import comb, gcd, lcm
from time import monotonic

@cache
def gaussian(j, i):
    if i == 0 or i == j:
        return 1
    return gaussian(j-1, i-1) + (gaussian(j-1, i) << i)

@cache
def kernel(d):
    return tuple((-1)**i * comb(d-i, i) for i in range(d//2+1))

@cache
def polynomials(p, j, circuit):
    r = p+j
    rows = [[0]*((r-d)//2+1) for d in range(r+1)]
    rows[r][0] = 1
    for b in range(1, p+1):
        ways = comb(p+int(circuit and b < p), b)
        for i in range(j+1-int(b == p)):
            n = (ways * gaussian(j, i)) << (b*(j-i))
            row = rows[r-b-i]
            a = polynomials(b, i, circuit and b == p)[0]
            for t, v in enumerate(a):
                row[t] += n*v
    def finish(top):
        a = [0]*((r-top)//2+1)
        for d in range(1,r+1):
            for h, v in enumerate(kernel(d-top)):
                s = v if d % 2 else -v
                for t, y in enumerate(rows[d]):
                    a[t+h] += s*y
        return tuple(a)
    return finish(0), finish(1) if circuit else None

@cache
def bernstein_scales(n):
    c = [comb(n,i) for i in range(n+1)]
    L = lcm(*c)
    return tuple((-1)**i*(L//v) for i,v in enumerate(c))

def boxes(g, refine):
    n = len(g)-1
    D = gcd(*g)
    initial = [s*(c//D) for s,c in zip(bernstein_scales(n),g)]
    found = []
    def visit(a, k, den):
        signs = [v > 0 for v in a if v]
        changes = sum(s != t for s,t in zip(signs,signs[1:]))
        if not changes:
            return
        if changes == 1 and (not refine or
                (0 < k and k+1 < den and
                 1024*(k+1)*(den-k) <= 1025*k*(den-k-1))):
            found.append((k,k+1,den))
            return
        if den.bit_length() > 180:
            raise ArithmeticError(("unresolved interval",k,den))
        left, right = [], []
        for j in range(n,-1,-1):
            left.append(a[0] << j)
            right.append(a[-1] << j)
            a = [x+y for x,y in zip(a,a[1:])]
        visit(left, 2*k, 2*den)
        if left[-1] == 0:
            found.append((2*k+1, 2*k+1, 2*den))
        visit(right[::-1], 2*k+1, 2*den)
    visit(initial,0,1)
    return found

def min_ratio(intervals):
    # For 0 < |z_1| < ... < |z_n| enclose min_i |z_{i+1}|/|z_i|.
    z = [(Fraction(a,d-a), Fraction(b,d-b)) for a,b,d in intervals]
    return (min(l2/u1 for (_,u1),(l2,_) in zip(z,z[1:])),
            min(u2/l1 for (l1,_),(_,u2) in zip(z,z[1:])))

def thousandths(bounds):
    a,b = bounds
    return (1000*a.numerator//a.denominator, -(-1000*b.numerator//b.denominator))

t0 = monotonic()
assert polynomials(4,2,True)[1] == (1860,25073,27519)
total = 0
by_shape = []
for r in range(6,76):
    for m in range(5,r):
        k = r-m+1
        g = polynomials(m-1,k,True)[1]
        isolated = boxes(g, r == 75)
        if len(isolated) != (r-1)//2 or not all(c > 0 for c in g):
            print("INSPECT", (m,k), "gamma ascending", g, "boxes", isolated, flush=True)
            raise SystemExit
        total += 1
        if r == 75:
            gap = min_ratio(isolated)
            by_shape.append((gap,m,k))
            if m in (5,10,20,30,38,39,50,60,70,74):
                print("rank 75", (m,k), "1000 * closest adjacent magnitude ratio in",
                      thousandths(gap), flush=True)
    if r % 10 == 0 or r == 75:
        print("every F5 parameter through rank",r,"certified:",total,
              "seconds",round(monotonic()-t0,1),flush=True)
lo = min(t[0][0] for t in by_shape)
hi, m, k = min((t[0][1],t[1],t[2]) for t in by_shape)
print("rank-75 minimum across all shapes and adjacent pairs, times 1000:",
      thousandths((lo,hi)), "upper bound attained by shape",(m,k),flush=True)
```
