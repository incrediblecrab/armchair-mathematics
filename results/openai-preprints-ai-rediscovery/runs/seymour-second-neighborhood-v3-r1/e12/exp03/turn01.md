```python
from itertools import combinations, product
from functools import reduce
from fractions import Fraction
from math import gcd, lcm
import heapq, random
import numpy as np
from scipy.optimize import linprog

rng = random.Random(610427)
I = range(4)
pairs = list(combinations(I, 2))
pc = int.bit_count
neg = [sum(1 << ((-i) % 6) for i in range(6) if a >> i & 1) for a in range(64)]
add = [[reduce(int.__or__, (1 << ((i+j) % 6) for i in range(6) for j in range(6)
                            if a >> i & 1 and b >> j & 1), 0)
        for b in range(64)] for a in range(64)]

def quotient(A):
    T = [row[:] for row in A]
    for i, k, j in product(I, repeat=3):
        T[i][j] |= add[A[i][k]][A[k][j]]
    return np.array([[2*pc(A[i][j])-pc(T[i][j]) for j in I] for i in I], dtype=int)

def completions(A, holes):
    for i, j in holes:
        free = 63 ^ (A[i][j] | neg[A[j][i]])
        s = free
        while True:
            B = [row[:] for row in A]
            B[i][j] |= s
            B[j][i] |= neg[free ^ s]
            yield (i,j,s), quotient(B)
            if s == 0:
                break
            s = (s-1) & free

def sample():
    A = [[0]*4 for _ in I]
    for i in I:
        A[i][i] = rng.choice([0,2,32]) | rng.choice([0,4,16])
    holes = tuple(rng.sample(pairs, 2))
    for i,j in pairs:
        h = rng.choice([2,3,4,5]) if (i,j) in holes else 0
        n = rng.randrange(7-h)
        t = list(range(6))
        rng.shuffle(t)
        A[i][j] = sum(1 << k for k in t[:n])
        A[j][i] = neg[sum(1 << k for k in t[n:6-h])]
    return A, holes

# Select a reproducible test case, preferring cases that can't be disposed of
# by a single row, a binary dual, or entrywise comparison with a completion.
Y = np.array([y for y in product(range(7),repeat=4) if 0 < sum(y) <= 6])
cost = np.array([sum(y) for y in Y])
binary = np.array([max(y) == 1 for y in Y])
keep = []
for serial in range(24000):
    A, holes = sample()
    M = quotient(A)
    if (M.max(axis=1) <= 0).any():
        continue
    ok = (Y @ M <= 0).all(axis=1)
    sym = M+M.T
    key = (not (ok & binary).any(), bool((sym > 0).any()),
           int(cost[ok].min()) if ok.any() else 7,
           -int(ok.sum()), int(sym.max()))
    item = (key, serial, A, holes)
    if len(keep) < 60:
        heapq.heappush(keep, item)
    elif item[:2] > keep[0][:2]:
        heapq.heapreplace(keep, item)

def rank(item):
    key, serial, A, holes = item
    M = quotient(A)
    n = sum((T >= M).all() for _,T in completions(A,holes))
    return (n == 0, *key, -n, serial)

_, _, A, holes = max(keep, key=rank)
M = quotient(A)
print("A (bit k = offset k):", A, "incomplete pairs:", holes)
print("Q:", M.tolist())

def det3(a,b,c):
    return (a[0]*(b[1]*c[2]-b[2]*c[1]) - a[1]*(b[0]*c[2]-b[2]*c[0])
            + a[2]*(b[0]*c[1]-b[1]*c[0]))

def primitive(v):
    g = reduce(gcd, v, 0)
    return tuple(a//g for a in v)

def dual(T):
    # Extreme rays of y>=0, yT<=0: three independent tight planes suffice.
    rows = np.vstack((np.eye(4,dtype=int),T.T)).tolist()
    rays = set()
    for rs in combinations(rows,3):
        v = tuple((-1)**k*det3(*(r[:k]+r[k+1:] for r in rs)) for k in I)
        if max(v) <= 0:
            v = tuple(-x for x in v)
        if min(v) < 0 or max(v) == 0:
            continue
        if all(sum(v[i]*int(T[i,j]) for i in I) <= 0 for j in I):
            rays.add(primitive(v))
    return min(rays, key=lambda v:(sum(x>0 for x in v),sum(v),v)) if rays else None

Id = np.eye(4,dtype=int)
def transfer(T):
    if (T >= M).all():
        return 'entrywise', Id.astype(object), Id.astype(object)
    # First try a diagonal Z. If this fails, allow all Z with row sums >=1.
    C = np.hstack((-np.kron(T,Id), np.kron(Id,M.T)))
    lower = np.hstack((np.zeros((4,16)), -np.kron(Id,np.ones((1,4)))))
    for diag in (True,False):
        bounds = [(0,None)]*16 + [(0,0) if diag and i!=j else (0,None)
                                    for i,j in product(I,repeat=2)]
        lp = linprog(np.ones(32), A_ub=np.vstack((C,lower)),
                     b_ub=[0]*16+[-1]*4, bounds=bounds, method='highs')
        if not lp.success:
            continue
        for cap in (1000,10**6,10**9):
            q = [Fraction(float(t)).limit_denominator(cap) for t in lp.x]
            scale = lcm(*(t.denominator for t in q))
            z = np.array([int(t*scale) for t in q],dtype=object)
            P, Z = (s.reshape(4,4) for s in np.split(z,2))
            if (min(z)>=0 and min(Z.sum(axis=1))>0 and
                (T.astype(object) @ P >= Z @ M.astype(object)).all()):
                return ('diagonal' if diag else 'general'),P,Z
        raise ArithmeticError("LP transfer did not reconstruct exactly")
    return None

print("original extreme-ray dual:",dual(M))
counts = {}
example = {}
for tag,T in completions(A, holes):
    sol = transfer(T)
    d = dual(T)
    if d is None:
        print("NO COMPLETED DUAL:",tag,T.tolist())
        continue
    if sol is None:
        print("NO TRANSFER:",tag,"completed dual",d)
        continue
    method,P,Z = sol
    y = primitive(tuple(np.array(d,dtype=object) @ Z))
    assert min(y)>=0 and max(y)>0
    assert all(sum(y[i]*int(M[i,j]) for i in I)<=0 for j in I)
    counts[method] = counts.get(method,0)+1
    print(tag,method,"completed dual",d,"transported dual",y)
    if method not in example:
        example[method] = (tag,T.tolist(),P.tolist(),Z.tolist())
print("counts:",counts,"first exact (tag,T,P,Z) by method:",example)
```
