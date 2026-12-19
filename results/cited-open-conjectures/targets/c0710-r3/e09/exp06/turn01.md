```python
from fractions import Fraction as F
from math import isqrt, gcd
from sympy import primerange
import numpy as np
from shutil import which
from importlib.util import find_spec

I = (0, 1, 2, 11, 17, 35)
P = (0, 600)
Ts = [None, (-24, 0), (-75, 0), (-200, 0)]
A = 24 + 75 + 200
B = 24*75 + 75*200 + 24*200

def add(U, V, p=None):
    if U is None: return V
    if V is None: return U
    x, y = U
    z, w = V
    if x == z:
        if ((y+w) % p if p else y+w) == 0: return None
        n, d = 3*x*x + 2*A*x + B, 2*y
    else:
        n, d = w-y, z-x
    m = (n * pow(d, -1, p)) % p if p else F(n)/d
    u = m*m-A-x-z
    v = m*(x-u)-y
    return (u % p, v % p) if p else (u, v)

def mul(k, U):
    R = None
    while k:
        if k & 1: R = add(R, U)
        k >>= 1
        if k: U = add(U, U)
    return R

def red(U, p):
    return None if U is None else tuple(x % p for x in U)

K = 100000
alive = [np.arange(1, K+1, dtype=np.int64) for t in Ts]
used = []
for p in primerange(3, 3000):
    p = int(p)
    if 51*125*176 % p == 0: continue
    Q = red(P, p)
    cycle = [None]
    U = Q
    while U is not None:
        cycle.append(U)
        U = add(U, Q, p)
    r = len(cycle)
    sq = {j*j % p for j in range(p)}
    for t, T in enumerate(Ts):
        if not len(alive[t]): continue
        Tbar = red(T, p)
        ok = []
        for U in cycle:
            V = add(U, Tbar, p)
            ok.append(V is None or (25-V[0]) % p in sq)
        alive[t] = alive[t][np.array(ok)[alive[t] % r]]
    used.append(p)
    if len(used) in (1, 5, 10, 25, 50):
        print("sieve", len(used), p, [len(row) for row in alive])
    if max((int(row[-1]) for row in alive if len(row)), default=0) <= 35:
        break
print("good primes used:", used)
print("remaining counts", [len(row) for row in alive])
print("remaining k by T:", [row[:100].tolist() for row in alive])

def issq(n):
    return n >= 0 and isqrt(n)**2 == n

bench = [(i, isqrt(1+24*i)) for i in range(57) if issq(1+24*i)]
print("benchmark (index,root):", bench)
for row, T in zip(alive, Ts):
    for k0 in row:
        k = int(k0)
        if k > 100:
            print("needs further sieve:", T, k)
            continue
        V = add(mul(k, P), T)
        if V is None:
            print("rational pole", k, T)
            continue
        d = F(25-V[0])
        if not (issq(d.numerator) and issq(d.denominator)): continue
        h = F(isqrt(d.numerator), isqrt(d.denominator))
        print("exact lift k,T,X,|s|:", k, T, V[0], h)
        for s in sorted({h, -h}):
            if not -7 < s < 5: continue
            lam = (5-s)/(5*(s+7))
            u, v = lam.numerator, lam.denominator
            q, a0 = u*v, v*v
            hits = [i for i in I if issq(a0+i*q)]
            print("s,lambda,seed hits:", s, lam, hits)
            if len(hits) != 6: continue
            windows = []
            for j in range(22):
                a = a0-j*q
                cert = [(i, isqrt(a+i*q)) for i in range(57) if issq(a+i*q)]
                windows.append(len(cert))
                if len(cert) > len(bench):
                    print("WIN N,q,a,certificate:", 57, q, a, cert)
            print("all 22 counts:", windows)

sq13 = {x*x % 13 for x in range(13)}
classes = [(a,q) for a in range(13) for q in range(13)
           if (a or q) and all((a+i*q) % 13 in sq13 for i in I)]
print("primitive (a,q) residues mod 13:", classes)
print("disks:", [(5,y) for y in range(13)
                 if (y*y-(49-25)*(100-25)*(225-25)) % 13 == 0])
print("arithmetic backends:", {s:which(s) for s in ('gp','sage','magma','mwrank')},
      {s:find_spec(s) is not None for s in ('cypari2','sage','flint')})
```
