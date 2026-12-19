```python
from collections import Counter
from fractions import Fraction
from functools import lru_cache, reduce
from math import gcd
import numpy as np
from sympy import Matrix

# Compute outer squares directly in rational torus normalizers, independently
# of the F4 fusion. The Tits lifts give a Weyl-group section in characteristic 2.
I = np.eye(6, dtype=np.int64)
C = 2*I.copy()
for i,j in [(0,1),(1,2),(2,3),(3,4),(2,5)]:
    C[i,j] = C[j,i] = -1
S = []
for i in range(6):
    a = I.copy()
    a[i] -= C[i]
    S.append(a)
sigma = I[[4,3,2,1,0,5]]
highest = np.array([1,2,3,2,1,2])
theta = highest @ C
z = np.array([1,2,0,1,2,0])
assert np.all(C @ z % 3 == 0)

def conjugates(x, gens):
    todo = [x]
    seen = {x.tobytes()}
    for y in todo:
        for s in gens:
            v = s @ y @ s
            k = v.tobytes()
            if k not in seen:
                seen.add(k)
                todo.append(v)
    return todo

def reps(gens, expected):
    gens = [s.astype(np.int16) for s in gens]
    todo = [np.eye(len(gens[0]), dtype=np.int16)]
    remaining = {todo[0].tobytes()}
    for w in todo:
        for s in gens:
            y = w @ s
            k = y.tobytes()
            if k not in remaining:
                remaining.add(k)
                todo.append(y)
    assert len(remaining) == expected
    for w in todo:
        if w.tobytes() in remaining:
            cl = conjugates(w, gens)
            remaining.difference_update(y.tobytes() for y in cl)
            yield w.astype(np.int64)
    assert not remaining

def torus(m):
    m = Matrix(m)
    d = abs(int(m.det()))
    assert d % 2 == 1
    gens = np.array((d*m.inv()).tolist(), dtype=np.int64).T
    pts = [np.zeros(m.rows, dtype=np.int64)]
    seen = {tuple(pts[0])}
    for v in pts:
        for u in gens:
            x = (v+u) % d
            if tuple(x) not in seen:
                seen.add(tuple(x))
                pts.append(x)
    assert len(pts) == d
    return d,pts

def reduce_fraction(v,d):
    e = reduce(gcd, map(int,v), int(d))
    return int(d)//e, tuple(int(x)//e for x in v)

@lru_cache(None)
def alcove(d,vt):
    v = np.array(vt, dtype=np.int64) % d
    for _ in range(500):
        y = C @ v
        neg = np.flatnonzero(y < 0)
        if len(neg):
            i = neg[0]
            v[i] -= y[i]
        else:
            over = int(theta @ v)-d
            if over <= 0:
                return reduce_fraction(v,d)
            v -= over*highest
    raise ArithmeticError("alcove reduction did not terminate")

def raw(v,d):
    return alcove(*reduce_fraction(v%d,d))

@lru_cache(None)
def project(k):
    d,vt = k
    v = np.array(vt)
    return min(raw(3*v+j*d*z,3*d) for j in range(3))

def key(v,d):
    return project(raw(v,d))

def order(v,d):
    return reduce_fraction(C @ v,d)[0]

bs = conjugates(sigma, S)
assert len(bs) == 45 and all(np.array_equal(b @ b,I) for b in bs)
all_odd, stable, squares = set(), set(), set()
nw = nc = nx = 0
for w in reps(S,51840):
    # F acts through -2w. A Weyl conjugate b of the pinned diagram
    # involution commuting with w gives an F-rational Tits lift of b.
    # This is the specified rational graph class by Lang in connected F4.
    d,pts = torus(I+2*w)
    nw += 1
    for v in pts:
        k = key(v,d)
        all_odd.add(k)
        if key(sigma @ v,d) == k:
            stable.add(k)
    for b in bs:
        if not np.array_equal(b @ w,w @ b):
            continue
        nc += 1
        for v in pts:
            # x=(v,b); x^2=(y,1); x^m=(v+(m//2)y,b).
            y = ((I+b) @ v) % d
            m = order(y,d)
            u = (v+(m//2)*y) % d
            h = (((d+1)//2)*u) % d
            # x^m = h b h^{-1} modulo the central C3, with h rational.
            assert np.all((C @ ((I-b) @ h-u)) % d == 0)
            assert np.all(((I+2*w) @ h) % d == 0)
            squares.add(key(y,d))
            nx += 1

blocks = [(0,4),(1,3),(2,),(5,)]
U = np.array([[int(i in b) for b in blocks] for i in range(6)])
SF = []
for block in blocks:
    s = reduce(np.matmul,(S[i] for i in block),I)
    r = (s @ U)[[b[0] for b in blocks]]
    assert np.array_equal(s @ U,U @ r)
    SF.append(r)
fusion = set()
for w in reps(SF,1152):
    d,pts = torus(2*w-np.eye(4,dtype=np.int64))
    fusion.update(key(U @ v,d) for v in pts)

# Every outer square with the required involution power is graph-stable.
# Thus equality with this upper bound proves no other normalizer or
# nontoral witness could enlarge our computed square mask.
assert fusion == squares == stable
def by_order(classes):
    return dict(sorted(Counter(order(np.array(v),d) for d,v in classes).items()))
print("E6 torus types, commuting (type,b) pairs, outer elements tested:",nw,nc,nx)
print("Odd classes:",by_order(all_odd))
print("Independent F4 fusion = outer-square hits:",by_order(squares))
print("Misses:",by_order(all_odd-squares))

G = 76532479683774853939200
# Independent all-order check: for |G|_p=p, each class of order p
# accounts for exactly |G|/p elements having their p-part in that class.
# Indeed C_G(s)=<s> times a p'-complement, since <s> is a central Sylow.
cnt = by_order(all_odd)
assert all(G % p == 0 and G % (p*p) != 0 for p in (11,19))
assert not any(m % 209 == 0 for m in cnt)
lower = sum(Fraction(cnt[p],p) for p in (11,19))
print("Exact proportion with order divisible by 11 or 19:",lower)
print("D lower bound:", G*lower, "; 325D-89|G| lower bound:",G*(325*lower-89))
print("After also including order 35:",lower+Fraction(cnt[35],35))
```
