```python
from math import comb, factorial
from importlib.util import find_spec
from ctypes.util import find_library

# Protecting d=32 at depth 6 needs its neighbor d=33 at depth 6,
# hence d=39 (not just 38) in the initial row.
D = 39
fac = [factorial(i) for i in range(D + 1)]
der = [1, 0]
for i in range(2, D + 1):
    der.append((i - 1) * (der[-1] + der[-2]))
weights = [[comb(d, j) * der[d-j] for j in range(d+1)] for d in range(D+1)]

def tail(n):
    C = [1, n-1]
    for j in range(2, D+1):
        C.append((n-j)*C[-1] - (j-1)*C[-2])
    squares = [v*v for v in C]
    a = []
    for d, w in enumerate(weights):
        v, rem = divmod(sum(u*s for u, s in zip(w, squares)), fac[d])
        assert rem == 0
        a.append(v)
    return a

scale = 10**9
mins = [(10**30, None, None)]*7
last = [0]*7
def check(a, n, finite):
    first = [None]*33
    for h in range(7):
        assert min(a) > 0, (n, h, "nonpositive", next(d for d,v in enumerate(a) if v <= 0))
        data = []
        for d in range(1,33):
            x, y = a[d]**2, a[d-1]*a[d+1]
            q = scale*x//y
            data.append((q,d))
            if first[d] is None and x >= 2*y and (x >= 3*y or x*x-3*x*y+y*y >= 0):
                first[d] = h
        q, d = min(data)
        if finite:
            if q < mins[h][0]:
                mins[h] = (q,n,d)
        else:
            print("infinity: depth, min floor(1e9 R), offset:",h,q,d)
        if h < 6:
            a = [a[0]**2]+[a[d]**2-a[d-1]*a[d+1] for d in range(1,len(a)-1)]
    missing = [d for d in range(1,33) if first[d] is None]
    if missing:
        print("not protected by depth 6:",n,missing)
        raise ArithmeticError("failed protection is not a negative iterate")
    if finite:
        last[max(first[1:])] += 1
    else:
        print("first protection at infinity, d=1..32:",first[1:])

# The supplied full-row certificate already gives depth <=5 for n<=194.
for n in range(195,801):
    check(tail(n), n, True)
print("195..800: minima (floor(1e9 R), n, d) by depth:",mins)
print("number of rows by first simultaneous protection depth of the 32 sites:",last)
# Leading coefficients are 1/d!; a common scaling leaves all ratios unchanged.
check([fac[D]//f for f in fac], "infinity", False)
print("available backends:", {s: bool(find_spec(s)) for s in ("flint","gmpy2","numba")})
print("native libraries:", {s: find_library(s) for s in ("flint","gmp","gmpxx")})
```
