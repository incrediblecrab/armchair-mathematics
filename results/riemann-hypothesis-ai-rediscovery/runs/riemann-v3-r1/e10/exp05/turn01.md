```python
from fractions import Fraction as F
from math import factorial

D = 2**180
def down(x): return F((x*D).__floor__(), D)
def up(x): return F((x*D).__ceil__(), D)
def box(a,b): return down(a), up(b)
def add(a,b): return box(a[0]+b[0], a[1]+b[1])
def sub(a,b): return box(a[0]-b[1], a[1]-b[0])
def mul(a,b):
    v = [x*y for x in a for y in b]
    return box(min(v),max(v))
def div(a,b):
    assert b[0] > 0
    return mul(a,(1/b[1],1/b[0]))
def pt(x): return (F(x), F(x))

def atan_box(t):
    assert 0 <= t <= F(1,5)
    z = sum((-1)**k*t**(2*k+1)/(2*k+1) for k in range(80))
    return box(z,z+t**161/161)

pi = sub(mul(pt(16),atan_box(F(1,5))),mul(pt(4),atan_box(F(1,239))))

def log_reduced(y):
    assert 1 <= y <= 2
    t = (y-1)/(y+1)
    z = 2*sum(t**(2*k+1)/(2*k+1) for k in range(64))
    return box(z,z+2*t**129/(129*(1-t*t)))

log2 = log_reduced(F(2))
def log_pos(y):
    assert y >= 1
    k = 0
    while y >= 2:
        y /= 2
        k += 1
    return add(mul(pt(k),log2),log_reduced(y))

bern = [F(1,6), F(-1,30), F(1,42), F(-1,30), F(5,66),
        F(-691,2730), F(7,6), F(-3617,510)]
H = []
for j,B in enumerate(bern,1):
    n = 2*j
    zeta = box(*(abs(B)*(2*p)**n/(2*factorial(n)) for p in pi))
    reciprocal = div(pt(F(4*n*n,n-1)),zeta)
    h = (log_pos(reciprocal[0])[0],log_pos(reciprocal[1])[1])
    x = F(n)-F(1,2)
    p = div(mul(mul(pt(6),log2),atan_box(x/(x*x+210))),pi)
    H.append(sub(h,p))

A = [[div(add(H[j],H[k]),pt(2*(j+1)+2*(k+1)-1))
      for k in range(8)] for j in range(8)]

def pivots(delta):
    a = [row.copy() for row in A]
    for j in range(8):
        a[j][j] = sub(a[j][j],pt(delta))
    out = []
    for k in range(8):
        pivot = a[k][k]
        out.append(pivot)
        if pivot[0] <= 0: break
        for i in range(k+1,8):
            for j in range(k+1,8):
                a[i][j] = sub(a[i][j],div(mul(a[i][k],a[k][j]),pivot))
    return out

for delta in (F(0),F(1,10**12),F(1,10**11),F(1,10**10)):
    piv = pivots(delta)
    print("shift",delta,"pivot enclosures in units of 10^-15:",
          [((a*10**15).__floor__(),(b*10**15).__ceil__()) for a,b in piv])
```
