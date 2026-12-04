```python
from fractions import Fraction
from itertools import combinations
from functools import reduce
from operator import xor
from math import prod, isqrt
from sympy import factorint

# Extract a compact, independently replayable rank certificate: global
# branch-point divisors and P, supplemented only by necessary local points.
T = (0, 1, 11, 13, 30, 45)
L = prod(T[1:])
E = tuple(-L//i for i in T[1:])
G = (-1, *sorted({2}.union(*(set(factorint(b-a)) for a,b in combinations(T,2)))))
P = tuple(-e for e in E)
branch = [tuple(e-z if z != e else prod(e-w for w in E if w != e) for z in E)
          for e in E]

def insert(B, v):
    while v:
        k = v.bit_length()-1
        if k not in B:
            B[k] = v
            return True
        v ^= B[k]
    return False

# Return (valuation parity, nonsquare-unit bit) at odd p; at 2 the
# unit bits are (u-1)/2 and (u^2-1)/8, each modulo 2.
def sc(p, n):
    assert n != 0
    if p == -1:
        return int(n < 0)
    v = 0
    while n % p == 0:
        n //= p
        v ^= 1
    if p == 2:
        u = n % 8
        return v | ((((u-1)//2)&1)<<1) | ((((u*u-1)//8)&1)<<2)
    return v | (int(pow(n%p, (p-1)//2, p) != 1)<<1)

def hilbert(p, a, b):
    if p == -1:
        return a & b
    v, w = a&1, b&1
    if p == 2:
        return (((a>>1)&1)*((b>>1)&1)) ^ (v*(b>>2)) ^ (w*(a>>2))
    return (v*(b>>1)) ^ (w*(a>>1)) ^ (v*w*((p-1)//2 & 1))

def row(p, h):
    assert reduce(xor, h) == 0
    return sum(hilbert(p, sc(p,g), h[i]^h[4]) << (i*len(G)+j)
               for i in range(4) for j,g in enumerate(G))

rows = {}
for p in G:
    for V in branch+[P]:
        insert(rows, row(p, [sc(p,n) for n in V]))
print("E, G:", E, G)
print("Rank of constraints from branch divisors and P alone:", len(rows))

def trial_x(p):
    for k in range(1,65):
        yield Fraction(k)
        yield Fraction(-k)
    for k in range(-3,16):
        step = Fraction(p)**k
        for e in E:
            for u in ((1,3,5,7) if p == 2 else range(1,p)):
                yield e+u*step

extras = []
for p in G[1:]:
    if len(rows) == 31:
        break
    for x in trial_x(p):
        a,b = x.numerator,x.denominator
        if any(a == e*b for e in E):
            continue
        h = [sc(p,a-e*b)^sc(p,b) for e in E]
        if reduce(xor,h) == 0 and insert(rows,row(p,h)):
            extras.append((p,str(x),tuple(h)))
        if len(rows) == 31:
            break

def global_sc(n):
    v,n = int(n<0),abs(n)
    for j,p in enumerate(G[1:],1):
        while n%p == 0:
            n //= p
            v ^= 1<<j
    assert n == 1
    return v

known = {}
for V in branch+[P]:
    v = sum(global_sc(n)<<(len(G)*i) for i,n in enumerate(V[:4]))
    assert all((v&r).bit_count()%2 == 0 for r in rows.values())
    insert(known,v)
print("Additional (place, x, local squareclasses) used:", extras)
print("Constraint rank, nullity, independent known global images:",
      len(rows),4*len(G)-len(rows),len(known))
assert 4*len(G)-len(rows) == len(known) == 5
print("Benchmark (index, root) at N=57:",
      [(i,isqrt(1+24*i)) for i in range(57) if isqrt(1+24*i)**2 == 1+24*i])
```
