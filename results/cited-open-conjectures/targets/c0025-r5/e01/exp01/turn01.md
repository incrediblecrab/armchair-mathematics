```python
from collections import Counter, deque
from fractions import Fraction
from math import gcd
import numpy as np
from sympy import Matrix

I = np.eye(4, dtype=np.int64)
# A[i,j] = <simple root i, simple coroot j>, Bourbaki order.
A = np.array([[2,-1,0,0],[-1,2,-2,0],[0,-1,2,-1],[0,0,-1,2]])
S = [I - np.outer(I[:,i], A[i]) for i in range(4)]
D = I[:,::-1] @ np.diag([1,1,2,2])
assert np.array_equal(D @ D, 2*I)
assert all(np.array_equal(D @ S[i], S[3-i] @ D) for i in range(4))

def key(x):
    return tuple(x.ravel())

W, words, index = [I], [""], {key(I): 0}
for i, w in enumerate(W):
    for j, s in enumerate(S):
        h = w @ s
        if key(h) not in index:
            index[key(h)] = len(W)
            W.append(h)
            words.append(words[i] + str(j+1))
assert len(W) == 1152

classes, seen = [], set()
for i in range(len(W)):
    if i in seen:
        continue
    orbit = {i}
    pending = [i]
    for k in pending:
        for j in range(4):
            h = index[key(S[j] @ W[k] @ S[3-j])]
            if h not in orbit:
                orbit.add(h)
                pending.append(h)
    assert not (orbit & seen)
    seen.update(orbit)
    classes.append((i, orbit))
assert len(classes) == 11

def torus(K):
    # ker(K : (Q/Z)^4 -> (Q/Z)^4) = K^{-1} Z^4 / Z^4.
    B = Matrix(K)
    det = int(B.det())
    n = abs(det)
    adj = np.array(B.adjugate(), dtype=np.int64)
    gens = [tuple(int(a) % n for a in v) for v in adj.T]
    zero = (0,0,0,0)
    pts, todo = {zero}, deque([zero])
    while todo:
        x = todo.popleft()
        for v in gens:
            y = tuple((a+b) % n for a,b in zip(x,v))
            if y not in pts:
                pts.add(y)
                todo.append(y)
    assert len(pts) == n
    return n, pts

for m in (1, 2):
    q = 2**(2*m+1)
    F = (2**m)*D
    # The outer nodes 1,4 give Levi type A1 x A1 with factors
    # exchanged. Its two rational torus types have reps 1 and s1.
    levi = (I, S[0])
    E = q*q-1
    for v in levi:
        n, pts = torus(v @ F-I)
        assert all(all(E*a % n == 0 for a in x) for x in pts)
    tests = np.concatenate([(v @ F-I) @ np.array(W) for v in levi])
    delta = Fraction()
    order_bound = Fraction()
    degree = (q*q+1)*(q**3+1)*(q**6+1)
    order = q**12*(q**6+1)*(q**4-1)*(q**3+1)*(q-1)
    assert order // degree == q**12*(q-1)**2*(q+1)
    print("q, line degree:", q, degree)
    print("word | Weyl class size | torus order | Levi hits by element order | outside")
    for i, C in classes:
        n, pts = torus(W[i] @ F-I)
        hits = Counter()
        killed = 0
        all_hit = (0 in C or index[key(S[0])] in C)
        for x in pts:
            d = n // gcd(n, *x)
            if E % d:
                continue
            killed += 1
            if all_hit or np.any(np.all((tests @ np.array(x)) % n == 0, axis=1)):
                hits[d] += 1
        outside = n-sum(hits.values())
        weight = Fraction(len(C), len(W)*n)
        delta += weight*outside
        order_bound += weight*(n-killed)
        print(words[i] or "id", len(C), n, sorted(hits.items()), outside)
    print("delta =", delta, "derangement count =", delta*order)
    print("325*A - 89*B =", 325*delta.numerator-89*delta.denominator)
    print("lower bound from orders alone =", order_bound)
```
