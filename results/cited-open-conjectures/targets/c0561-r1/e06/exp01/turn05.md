```python
from itertools import permutations
from math import comb
from fractions import Fraction as Fr
from collections import Counter
import numpy as np

# Solver-independent replay with complement-symmetric charges, in sixths.
# k=|U|; l,r count strict steps below/above U in the outside pattern family.
C2 = ((0, 0, 0), (0, 0, 1))
C3 = ((0, 3, 4), (2, 4, 5))
def charge6(s, k, l, r):
    if s < 2 or k in (0, 3):
        return 0
    if k == 2:
        l, r = r, l
    return (C2 if s == 2 else C3)[l][r]

def cells(n):
    return [[sum(1 << x for x in range(1 << n) if x & q == t)
             for t in range(1 << n) if t & q == t] for q in range(1 << n)]

def ballot(p, chosen, balance):
    for x in p:
        balance += -1 if x < chosen else 1
        if balance < 0:
            return False
    return True

w = [Fr(sum(ballot(p, s, 0) for p in permutations(range(6))), 720)
     for s in range(4)]
g = [[Fr(sum(ballot(p, t, 6-2*s) for p in permutations(range(3))), 6)
      for t in range(4)] for s in range(4)]
induced = [sum(comb(6,s)*comb(3,j-s)*w[s]*g[s][j-s]
               for s in range(4) if 0 <= j-s <= 3)/Fr(comb(9,j))
           for j in range(10)]
assert [252*x for x in induced] == [252,224,189,144,84,0,0,0,0,0]
print("induced nine-point coefficients times 252:", [int(252*x) for x in induced])

c = cells(3)
outside = [Counter() for s in range(4)]
for P in range(256):
    U = [u for u in range(8) if P >> u & 1]
    h = [0]*4
    for q, zs in enumerate(c):
        if all(P & z for z in zs):
            h[q.bit_count()] += 1
    L, R = {}, {}
    for u in U:
        L[u] = max((1+L[v] for v in U if v != u and u & v == v), default=0)
    for u in reversed(U):
        R[u] = max((1+R[v] for v in U if v != u and u & v == u), default=0)
    for s in range(4):
        margin = 6*(sum(x*y for x,y in zip(g[s],h))-len(U))
        margin += sum(charge6(s,u.bit_count(),L[u],R[u]) for u in U)
        assert margin.denominator == 1 and margin >= 0
        outside[s][int(margin)] += 1
print("outside (minimum margin in sixths, number tight):",
      [(min(z), z[0]) for z in outside], flush=True)

# Direct include-in-increasing-order recursion over ALL labeled six-point
# antichains; no orbit representatives, LP, or seven-point result.
ALL = (1 << 64)-1
lo = [sum(1 << y for y in range(64) if y & x == y) for x in range(64)]
hi = [sum(1 << y for y in range(64) if y & x == x) for x in range(64)]
cs = [(q.bit_count(), [np.uint64(z) for z in zs]) for q,zs in enumerate(cells(6))
      if 1 <= q.bit_count() <= 3]
W = [int(120*x) for x in w]
assert W == [120,100,72,30]
tab = np.array(C3, dtype=np.int16).ravel()
fs, ds, es, ns = [], [], [], []
hist = [Counter(), Counter()]
num = 0

def inspect():
    global num
    F = np.array(fs, dtype=np.uint64)
    D = np.array(ds, dtype=np.uint64)  # complement of downward closure
    E = np.array(es, dtype=np.uint64)  # complement of upward closure
    base = W[0]*(F != 0).astype(np.int16) - 120*np.array(ns, dtype=np.int16)
    cost = np.zeros(len(F),dtype=np.int16)
    for s,zs in cs:
        sh = np.ones(len(F),dtype=bool)
        if s >= 2:
            l1 = sh.copy()
            r2 = sh.copy()
            if s == 3:
                r1 = sh.copy()
        for z in zs:
            sh &= (F & z) != 0
            if s >= 2:
                l1 &= (D & z) != 0
                t = E & z
                r2 &= (t & (t-np.uint64(1))) != 0
                if s == 3:
                    r1 &= t != 0
        base += W[s]*sh
        if s == 2:
            cost += 12*(sh & l1 & r2)
        elif s == 3:
            j = 3*l1.astype(np.int8) + r1.astype(np.int8) + r2.astype(np.int8)
            cost += 5*tab[j]*sh
    # k=2 follows from k=1 by complementing all six inside coordinates;
    # k=0,3 have cost zero.
    for i,arr in enumerate((base, base-cost)):
        if arr.min() < 0:
            a = int(arr.argmin())
            raise AssertionError((i, fs[a], int(arr[a])))
        v,n = np.unique(arr, return_counts=True)
        hist[i].update({int(x):int(y) for x,y in zip(v,n)})
    num += len(fs)
    fs.clear(); ds.clear(); es.clear(); ns.clear()

def visit(F, free, down, up, size):
    fs.append(F); ds.append(ALL ^ down); es.append(ALL ^ up); ns.append(size)
    if len(fs) == 8192:
        inspect()
    while free:
        z = free & -free
        free ^= z
        a = z.bit_length()-1
        visit(F|z, free & ~(lo[a]|hi[a]), down|lo[a], up|hi[a], size+1)

visit(0, ALL, 0, 0, 0)
if fs:
    inspect()
assert num == 7828354
print("all labeled inside families:",num)
print("inside (minimum margin in 120ths, number tight, least positive margin):",
      [(min(z), z[0], min(x for x in z if x > 0)) for z in hist])
```
