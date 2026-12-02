```python
from collections import Counter, defaultdict, deque
from fractions import Fraction
from math import gcd
import numpy as np
from sympy import Matrix

q, x = 8, 2
I = np.eye(4, dtype=np.int64)
A = np.array([[2,-1,0,0],[-1,2,-2,0],[0,-1,2,-1],[0,0,-1,2]], dtype=np.int64)
S = [I - np.outer(A[:,i], I[i]) for i in range(4)]
F = np.diag([2*x,2*x,x,x]) @ I[::-1]
assert np.array_equal(F @ F, q*I)
assert all(np.array_equal(F @ S[i], S[3-i] @ F) for i in range(4))

W, words, index = [I], [""], {I.tobytes(): 0}
for w, word in zip(W, words):
    for i, s in enumerate(S):
        v = w @ s
        if v.tobytes() not in index:
            index[v.tobytes()] = len(W)
            W.append(v)
            words.append(word + str(i+1))
assert len(W) == 1152
Wa = np.stack(W)
seen, reps, z = {}, [], []
for k, w in enumerate(W):
    if k in seen:
        continue
    j = len(reps)
    reps.append(k)
    todo, seen[k], size = [k], j, 0
    while todo:
        h = todo.pop()
        size += 1
        for i in range(4):
            h1 = index[(S[i] @ W[h] @ S[3-i]).tobytes()]
            if h1 not in seen:
                seen[h1] = j
                todo.append(h1)
    z.append(1152 // size)
assert len(reps) == 11 and sum(Fraction(1,a) for a in z) == 1

# In simple-root coordinates, the finite torus is ker(wF-I) on (Q/Z)^4.
def torus(w):
    B = Matrix(w @ F - I)
    d = abs(int(B.det()))
    gens = np.array(B.adjugate(), dtype=np.int64).T % d
    pts, todo = {(0,)*4}, deque([(0,)*4])
    while todo:
        v = todo.popleft()
        for g in gens:
            u = tuple(map(int, (v+g) % d))
            if u not in pts:
                pts.add(u)
                todo.append(u)
    assert len(pts) == d
    return d, pts

orders, incid = [], defaultdict(Counter)
for j, k in enumerate(reps):
    d, pts = torus(W[k])
    orders.append(d)
    for p in pts:
        g = gcd(d, *p)
        n = d//g
        orbit = (Wa @ np.array(p, dtype=np.int64))//g % n
        a = min(map(tuple, orbit.tolist()))
        incid[(n,a)][j] += 1
assert len(incid) == q*q

# A semisimple class meets the rational Levi iff it meets one of its
# two torus types, represented in W(F4) by F and s_1 F.
lev = {seen[0], seen[index[S[0].tobytes()]]}
print("torus (index, word, |T|, |C_W(wF)|, Levi type):")
for j,k in enumerate(reps):
    print(j, words[k] or "id", orders[j], z[j], j in lev)
rows = defaultdict(list)
for (n,a), counts in incid.items():
    rows[tuple(sorted(counts.items()))].append(n)
total = delta = Fraction()
print("zero packets: (torus index, orbit intersection size); orders; #semisimple classes; mass")
for profile, ns in sorted(rows.items()):
    # Rational torus averaging: each semisimple packet includes all
    # commuting unipotent parts, not just its semisimple element.
    mass = len(ns)*sum(Fraction(c, z[j]*orders[j]) for j,c in profile)
    total += mass
    if not any(j in lev for j,c in profile):
        delta += mass
        print(profile, sorted(Counter(ns).items()), len(ns), mass)
assert total == 1
chambers = (1+q)*(1+q*q)*sum(q**(3*i) for i in range(4))
degree = chambers//(1+q)
assert degree == (q*q+1)*(q**3+1)*(q**6+1)
print("degree, delta, delta-89/325:", degree, delta, delta-Fraction(89,325))
```
