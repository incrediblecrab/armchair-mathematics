```python
from functools import cache
from math import comb, factorial
from time import monotonic
from importlib.util import find_spec
from shutil import which
from ctypes.util import find_library

start = monotonic()
def mink(n):
    v = 1
    for p in range(2, n+2):
        if any(p % q == 0 for q in range(2, int(p**0.5)+1)):
            continue
        a = p-1
        while a <= n:
            v *= p**(n//a)
            a *= p
    return v

T = [mink(2*g) for g in range(51)]

# F is T[genus] times <tau_0^j tau_2^m tau_3^r tau_4^s tau_d>,
# with the distinguished degree d fixed by dimension.
@cache
def F(g, j, m, r, s):
    w = m+2*r+3*s
    M = m+r+s
    d = 3*g-2+j-w
    if d < 0:
        return 0
    if g == 0:
        if j+M+1 < 3:
            return 0
        return factorial(j+M-2)//(factorial(d)*2**m*6**r*24**s)
    if j:
        a = F(g,j-1,m,r,s) if d else 0
        if m:
            a += m*(2*g+j+M-3)*F(g,j-1,m-1,r,s)
        if r:
            a += r*F(g,j-1,m+1,r-1,s)
        if s:
            a += s*F(g,j-1,m,r+1,s-1)
        return a
    # Integrated first KdV equation: distinguish tau_(d+1) before string.
    a = (T[g]//(12*T[g-1]))*F(g-1,4,m,r,s)
    for i in range(m+1):
        for k in range(r+1):
            for l in range(s+1):
                u = i+2*k+3*l
                if u%3 != 2:
                    continue
                h = (u+1)//3
                if i:
                    P = F(h,2,i-1,k,l)
                elif k:
                    P = F(h,2,i,k-1,l)
                else:
                    P = F(h,2,i,k,l-1)
                a += (comb(m,i)*comb(r,k)*comb(s,l)*P*
                      (T[g]//(T[h]*T[g-h]))*F(g-h,2,m-i,r-k,s-l))
    a, rem = divmod(a,2*g+M)
    assert rem == 0, (g,m,r,s,rem)
    if m:
        a -= m*(2*g+M-2)*F(g,0,m-1,r,s)
    if r:
        a -= r*F(g,0,m+1,r-1,s)
    if s:
        a -= s*F(g,0,m,r+1,s-1)
    return a

x = F(50,0,24,2,0)
unit = T[50]//5**31
assert unit%5 and x%5**6 == 0
res = x//5**6 * pow(unit,-1,5) % 5
assert res == 4
print("witness: T100*I mod 5^7 =", x%5**7, "; 5^25*I mod 5 =",res)
assert F(50,0,0,0,0)*24**50*factorial(50) == T[50]
new = old = pure_new = pure_old = 0
for s in range(50):
    for r in range((147-3*s)//2+1):
        if 147-3*s-2*r >= 0:
            pure_new += r+s>3
            pure_old += r+s<=3
        n = max(0,144-3*s-2*r)
        if r+s+1>3:
            new += n
        else:
            old += n
print("d>=5 (new,settled):",new,old,"; pure (new,settled):",pure_new,pure_old)
print("witness seconds",round(monotonic()-start,2),F.cache_info())
print("available accelerators:", {p:bool(find_spec(p)) for p in ("flint","gmpy2","numba")}, 
      "C++:",which("g++"),"GMP:",find_library("gmp"))
```
