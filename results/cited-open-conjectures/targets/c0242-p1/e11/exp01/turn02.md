```python
from math import comb
from bisect import bisect_left, bisect_right
from importlib.util import find_spec
from ctypes.util import find_library
from shutil import which
import numpy as np
from sympy import primerange

print("Lattice backends:", {s: bool(find_spec(s)) for s in ("flint","fpylll","cypari2","numba")})
print("Native tools:", {s: which(s) for s in ("g++","fplll","gp")})
print("Native libraries:", {s: find_library(s) for s in ("flint","fplll","gmp")}, flush=True)

n = 8198
P = list(reversed(list(primerange(4100,8192))))
H = [0]  # two bits per trit; the index is its absolute weight
old = 7

def block(A, B, p):
    x = y = np.zeros(1, dtype=np.int64)
    for a,b in zip(A,B):
        x = np.concatenate((x, (x+a)%p, (x+2*a)%p))
        y = np.concatenate((y, (y+b)%p, (y+2*b)%p))
    return x,y

def tobits(i):
    v = j = 0
    while i:
        i,t = divmod(i,3)
        v |= t << (2*j)
        j += 1
    return v

for p in P[1:]:
    d = n-p
    g = d-old
    if g >= 30:
        print("next prime", p, "gap",g,"parents",len(H), flush=True)
        break
    a = [(-1)**k*comb(d,k)%p for k in range(d+1)]
    b = [v*(d-2*k)**2%p for k,v in enumerate(a)]
    l = min(g, min(range(g+1),key=lambda j: 3**j+len(H)*3**(g-j)))
    X,Y = block(a[old+1:old+1+l],b[old+1:old+1+l],p)
    U,V = block(a[old+1+l:],b[old+1+l:],p)
    keys = X*p+Y
    ix = np.argsort(keys)
    keys = keys[ix]
    out = []
    for h in H:
        z = h
        e = f = 0
        while z:
            k = ((z & -z).bit_length()-1)//2
            t = (z>>(2*k))&3
            e += a[k]*t
            f += b[k]*t
            z ^= t<<(2*k)
        goals = (-e-U)%p*p + (-f-V)%p
        lo = keys.searchsorted(goals, "left")
        hi = keys.searchsorted(goals, "right")
        for r in np.flatnonzero(lo < hi):
            w = h | (tobits(int(r)) << (2*(old+1+l)))
            out.extend(w | (tobits(int(ix[i])) << (2*(old+1))) for i in range(lo[r],hi[r]))
    H = out
    old = d
    assert 0 in H
    print("p, last k, parents after both even moments:",p,d,len(H),flush=True)
```
