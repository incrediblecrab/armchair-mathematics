```python
from collections import Counter, defaultdict
from functools import cache
from itertools import permutations
from sympy import symbols, series, expand

def mul(a, b):
    c = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                c[i+j] += x*y
    return c

def qints(lengths):
    a = [1]
    for n in lengths:
        assert n >= 1
        b, acc = [], 0
        for j in range(len(a)+n-1):
            if j < len(a):
                acc += a[j]
            if j >= n:
                acc -= a[j-n]
            b.append(acc)
        a = b
    return a

@cache
def gaussian(n, r):
    if not 0 <= r <= n:
        return ()
    if r == 0 or r == n:
        return (1,)
    if r > n-r:
        return gaussian(n, n-r)
    a, b = gaussian(n-1, r-1), gaussian(n-1, r)
    c = list(a) + [0]*(r*(n-r)+1-len(a))
    for j,v in enumerate(b):
        c[r+j] += v
    return tuple(c)

# Unreversed finite Macdonald scalar product, without orbit grouping.
H = {((0,0,0),0):1}
for i,j in permutations(range(3),2):
    for h in (0,1):
        U = Counter(H)
        for (d,e),v in H.items():
            f = list(d)
            f[i] += 1
            f[j] -= 1
            U[tuple(f),e+h] -= v
        H = {k:v for k,v in U.items() if v}
ctH = [H.get(((0,0,0),h),0) for h in range(7)]
shifts = defaultdict(list)
for (d,h),v in H.items():
    shifts[d].append((h,v))

def ct_numerator(m):
    s, a, b = 2*m, 3*m+1, 3*m-1
    C = Counter()
    for d, he in shifts.items():
        x,y,z = (s-i for i in d)
        if min(x,y,z) < 0:
            continue
        for u in range(b,a+1):
            v = x+y-u
            if not (0 <= v <= b and v <= x <= u):
                continue
            g = mul(mul(gaussian(a-b,a-u), gaussian(b,v)), gaussian(u-v,x-v))
            for h,e in he:
                for j,w in enumerate(g):
                    C[h+j] += e*w
    C = {i:v for i,v in C.items() if v}
    F = qints(l+i for l in range(1,s+1) for i in (0,2,4))
    return mul(F, [C.get(j,0) for j in range(max(C)+1)])

# Candidate from the exact bivariate factorization: B(z)=z^E A(1/z).
# Its only non-product factor is U(z^m,z)/(1-z), written as intervals.
def factored_reverse(m):
    lengths = [*range(1,3*m), *range(m,2*m+1),
               *range(m+3,2*m+3), *range(m+6,2*m+5)]
    u = [0]*(3*m+8)
    for start, stop in zip((0,m,m+1,m+3,2*m),
                           (2*m+5,3*m+4,3*m+5,3*m+6,3*m+8)):
        for j in range(start,stop):
            u[j] += 1
    return mul(qints(lengths),u)

for m in range(1,13):
    E = 9*m*m+9*m+1
    B = factored_reverse(m)
    lo = E-len(B)+1
    assert lo == 6*m-2 and B[0] == B[-1] == 1 and min(B) > 0
    primal = [0]*lo + B[::-1]
    assert ct_numerator(m) == mul(ctH,primal)
    j1,j2 = m+2,2*m+2
    fac = qints(range(1,6*m+1))
    assert B[:j1] == fac[:j1] and B[j1] == fac[j1]-1
    if m <= 5:
        print("m, full support, A[E-j1], A[E-j2], checks:",m,(lo,E),
              B[j1],B[j2],"full polynomial identity")
print("Full untruncated constant-term identity verified for m=1..12.")

# In B/[6m]!, the factors beyond U are three Pochhammer intervals
# [m,2m], [m+3,2m+2], [m+6,2m+4], divided by [3m,6m].
# Expand in Y=z^m to second order using the infinite tails of those intervals.
z = symbols("z")
D = (1+z**3+z**6)/(1-z)
L1 = (1+z+z**3)-D
L2 = (1-z**5) - (1+z+z**3)*D + (z+z**3+z**5)/(1-z)
L2 += (D**2-(1+z**6+z**12)/(1-z**2))/2
assert expand((1-z)*L1 + z**2+z**4+z**6).cancel() == 0
l2 = series(L2,z,0,7).removeO().expand()
print("[Y] quotient:", "-(z^2+z^4+z^6)/(1-z)")
print("[Y^2 z^0..6] quotient:", [l2.coeff(z,i) for i in range(7)])
print("For every m>=7, quotient at offsets 2m..2m+6:",
      [l2.coeff(z,i)-3 for i in range(7)])
```
