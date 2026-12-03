```python
from math import comb, factorial, prod
from collections import Counter
from time import monotonic

try:
    from gmpy2 import mpz as Z
except ImportError:
    Z = int

N = 256
start = monotonic()
fac = [Z(factorial(i)) for i in range(2*N + 1)]

# Independent complete reference row: prepend rows to a partition mu.
# Its hook product gains the factor (w+h)! / prod_i(w+i-mu_i).
def hook_row(n):
    row = [0] * (n + 1)
    def visit(rem, low, shifts, hooks):
        h = len(shifts)
        f = (fac[n] // hooks) * prod(rem + b for b in shifts) // fac[rem + h]
        row[rem] += f*f
        for w in range(low, rem//2 + 1):
            new_hooks = hooks * fac[w+h] // prod(w+b for b in shifts)
            visit(rem-w, w, (1-w,) + tuple(b+1 for b in shifts), new_hooks)
    visit(n, 1, (), 1)
    return row[1:]

ref60 = hook_row(60)
assert sum(ref60) == fac[60]
print("Independent hook-length row n=60 ready", flush=True)

# In the (m!)^2-scaled basis the Toda numerator pairs i+j=m+1.
# Its paired weights are (binom(m,i)-binom(m,i-1))^2.
C2, W = [], []
for m in range(2*N + 1):
    c = [Z(1)]
    for i in range(1, m+1):
        c.append(c[-1] * (m-i+1) // i)
    C2.append([x*x for x in c])
    W.append([(c[i] - (c[i-1] if i else 0))**2 for i in range(m//2+1)])

old = [Z(1)] + [Z(0)] * (2*N)
cur = [Z(1)] * (2*N+1)
rows = {n: [Z(1)] for n in range(60, N+1)}
for k in range(1, N):
    # cur represents D_k. Division by D_{k-1} is triangular (constant 1).
    top = len(cur)-2
    nxt = fac[:k+2]
    for m in range(k+2, top+1):
        rhs = sum(w * cur[i] * cur[m+1-i] for i,w in enumerate(W[m]))
        c = C2[m]
        if k != 1:
            rhs -= sum(c[i] * old[i] * nxt[m-i] for i in range(1, m+1))
        nxt.append(rhs)
    for n in range(max(60,k+1), N+1):
        rows[n].append(nxt[n]-cur[n])
    old, cur = cur, nxt
    if k % 64 == 0:
        print("Toda completed k =", k+1, "seconds", round(monotonic()-start), flush=True)

assert rows[60] == ref60
for n, row in rows.items():
    assert len(row) == n and min(row) > 0 and sum(row) == fac[n]
    assert row[1] == comb(2*n,n)//(n+1)-1
    assert row[-2:] == [(n-1)**2, 1]
print("All complete rows verified; n=60 matches hook lengths entrywise", flush=True)

def inspect(row):
    a = row
    history = []
    t = 0
    while True:
        if min(a) < 0:
            k = next(i+1 for i,x in enumerate(a) if x < 0)
            return t, k, a[k-1], history
        nxt = []
        least = (10000, 0)  # cap only the diagnostic, at a ratio of 10
        certified = True
        for i,x in enumerate(a):
            A = x*x
            B = a[i-1]*a[i+1] if 0 < i < len(a)-1 else 0
            nxt.append(A-B)
            if B and A < 10*B:
                s = int((1000*A)//B)
                least = min(least, (s, i+1))
                if s < 2618:
                    certified = False
                elif s == 2618 and (2*A-3*B)**2 < 5*B*B:
                    certified = False
        history.append(least)
        if certified:
            return t, None, None, history
        a = nxt
        t += 1

stops = Counter()
runs = []
margins = {}
for n, row in rows.items():
    d, k, value, h = inspect(row)
    if n == 60:
        assert d == 4 and h[4] == (4832, 37)
    if k is not None:
        print("NEGATIVE (n,k,t) =", (n,k,d), "bit length", int(-value).bit_length())
        print("Base counts, k-t through k+t:",
              [int(row[j-1]) if 1 <= j <= n else 0 for j in range(k-d,k+d+1)])
        print("Preceding minima (floor(1000*ratio), index):", h)
        break
    if n >= 61:
        stops[d] += 1
        if not runs or runs[-1][2] != d:
            runs.append([n,n,d])
        else:
            runs[-1][1] = n
        margins[d] = min(margins.get(d, (10001,0,0)), (h[d][0],n,h[d][1]))
    if n in (60,61,80,100,128,160,192,224,256):
        print("n", n, "stop", d, "minima from depth 4:", h[4:], flush=True)
else:
    print("NO NEGATIVE through n =", N)
print("Certified runs [first n,last n,first stopping depth]:", runs)
print("Counts by stopping depth:", dict(stops))
print("Lowest certified floor(1000*ratio), n, k by stopping depth:", margins)
print("Seconds:", round(monotonic()-start))
```
