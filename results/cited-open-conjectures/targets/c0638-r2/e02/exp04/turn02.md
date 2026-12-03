```python
from math import factorial
from time import monotonic
from decimal import Decimal, localcontext
import numpy as np
from sympy import nextprime

def inv_series(f, length, p):
    assert f[0] == 1
    v = np.ones(1, dtype=np.int64)
    while len(v) < length:
        h = len(v)
        end = min(2*h, length)
        e = np.convolve(f[:end], v)[h:end] % p
        correction = np.convolve(e, v)[:end-h] % p
        v = np.concatenate((v, (-correction) % p))
    return v

def residues(n, k, p):
    d = n+k
    assert p > d and d*(p-1)**2 < 2**63
    fac = [1]
    for i in range(1, d+1):
        fac.append(fac[-1]*i % p)
    inv = pow(fac[-1], -1, p)
    cur = np.empty(d+1, dtype=np.int64)
    for i in range(d, -1, -1):
        cur[i] = inv*inv % p
        inv = inv*i % p
    idx = np.arange(1, d+1, dtype=np.int64)
    prev = None
    triple = []
    for j in range(1, k+1):
        size = len(cur)-1
        b = idx[:size]*cur[1:] % p
        a = idx[:size]*b % p
        num = np.convolve(a, cur[:size])[:size] % p
        num[1:] -= np.convolve(b, b)[:size-1] % p
        num %= p
        nxt = num if prev is None else (
            np.convolve(num, inv_series(prev, size, p))[:size] % p)
        assert nxt[0] == 1
        if j+1 in (k-1, k, k+1):
            triple.append(int(nxt[n]-cur[n])*fac[n]**2 % p)
        prev, cur = cur, nxt
    return triple

start = monotonic()
n, k = 729, 46  # m=3; -2.339 < a < -2.338 gives floor(3a)=-8
bound = factorial(n)
P = [0, 0, 0]
Q, p, count = 1, 60_000_000, 0
while Q <= bound:
    p = int(nextprime(p))
    if count == 0:
        ref = (3357908435695704926361250069263571652514909173879703582576883660372592718627655330339701,
               14643219060755803031702416048587212156845113085779902327811352832401257493980560746207977,
               29922577345434731150498592565337851239765871229074685458474875040410434192407154543837709)
        assert residues(64, 11, p) == [v % p for v in ref]
    a = residues(n, k, p)
    t = pow(Q, -1, p)
    P = [x + Q*((y-x)*t % p) for x, y in zip(P, a)]
    Q *= p
    count += 1
    if count % 50 == 0:
        print("primes", count, "seconds", round(monotonic()-start, 2), flush=True)

check = int(nextprime(p))
assert residues(n,k,check) == [x % check for x in P]
assert all(0 < x <= bound for x in P) and sum(P) <= bound
l,c,r = P
num, den = c*c, l*r
print("n,k", n,k, "primes", count, "last", p, "extra check", check,
      "bits(Q),bits(n!)", Q.bit_length(), bound.bit_length())
print("P minor sign", (num>den)-(num<den))
print("floor(10^15 R)", 10**15*num//den)
print("floor(10^15 R^9)", 10**15*num**9//den**9)
with localcontext() as ctx:
    ctx.prec = 32
    print("9 log R", 9*(Decimal(num)/Decimal(den)).ln())
if num <= den:
    print("P triple", P, "minor", num-den)
print("seconds", round(monotonic()-start, 2))
```
