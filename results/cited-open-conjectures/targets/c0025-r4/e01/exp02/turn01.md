```python
from collections import Counter, defaultdict, deque
from fractions import Fraction
from math import gcd, isqrt
from shutil import which
import numpy as np
from sympy import Matrix

print("Table software:", {p: which(p) for p in ("gap", "sage", "julia")})

# Cocharacter lattice of F4, with long simple roots 1,2.
I = np.eye(4, dtype=np.int64)
A = np.array([[2,-1,0,0],[-1,2,-2,0],[0,-1,2,-1],[0,0,-1,2]])
S = [I - np.outer(I[i], A[i]) for i in range(4)]
D = np.fliplr(I) @ np.diag([1,1,2,2])
assert np.array_equal(D @ D, 2*I)
assert all(np.array_equal(D @ S[i], S[3-i] @ D) for i in range(4))

W, inv, words = [I], [I], [""]
ind = {I.tobytes(): 0}
for i, x in enumerate(W):
    for j, r in enumerate(S):
        y = x @ r
        if y.tobytes() not in ind:
            ind[y.tobytes()] = len(W)
            W.append(y)
            inv.append(r @ inv[i])
            words.append(words[i] + str(j+1))
assert len(W) == 1152
W = np.array(W)
twisted_inv = (D @ np.array(inv) @ D) // 2

types, assigned = [], {}
for i, w in enumerate(W):
    if i not in assigned:
        orbit = {ind[x.tobytes()] for x in W @ w @ twisted_inv}
        assert not orbit.intersection(assigned)
        assigned.update(dict.fromkeys(orbit, len(types)))
        types.append((i, 1152 // len(orbit)))
assert len(types) == 11
# The rank-one Levi on nodes {1,4} has fixed derived group SL2(q).
# Its two rational torus types are represented by 1 and s1.
levi = {assigned[0], assigned[ind[S[0].tobytes()]]}
assert len(levi) == 2

def torus(M):
    M = Matrix(M.tolist())
    d = abs(int(M.det()))
    assert d % 2 == 1
    adj = M.adjugate()
    gens = [tuple(int(adj[i,j]) % d for i in range(4)) for j in range(4)]
    zero = (0,0,0,0)
    pts, todo = {zero}, deque([zero])
    while todo:
        v = todo.popleft()
        for a in gens:
            u = tuple((x+y) % d for x,y in zip(v,a))
            if u not in pts:
                pts.add(u)
                todo.append(u)
    assert len(pts) == d
    return d, pts

def test(q):
    m = isqrt(q//2)
    assert 2*m*m == q
    G = q**12 * (q**6+1) * (q**4-1) * (q**3+1) * (q-1)
    P = q**12 * (q-1)**2 * (q+1)
    degree = (q*q+1)*(q**3+1)*(q**6+1)
    assert G == degree*P
    print("\nq =", q, "degree =", degree)
    sizes, intersections = [], defaultdict(Counter)
    cache = {}
    for j, (i,c) in enumerate(types):
        d, pts = torus(W[i] @ (m*D) - I)
        sizes.append(d)
        for v in pts:
            h = gcd(d, *v)
            e, v = d//h, tuple(x//h for x in v)
            k = (e,v)
            if k not in cache:
                images = (W @ np.array(v, dtype=np.int64)) % e
                enc = ((images[:,0]*e+images[:,1])*e+images[:,2])*e+images[:,3]
                cache[k] = (e,int(enc.min()))
            intersections[cache[k]][j] += 1
    assert len(intersections) == q*q
    assert sorted(sizes[j] for j in levi) == [(q-1)**2, q*q-1]
    print("torus id, w in wF, |T|, |C_W(wF)|, in Levi:")
    for j, (i,c) in enumerate(types):
        print(j, words[i] or "1_W", sizes[j], c, j in levi)

    # A semisimple class is labelled by its absolute Weyl orbit; its
    # algebraic centralizer is connected. The torus averaging formula
    # gives the weight of the entire Jordan fiber (all unipotent parts).
    total = delta = Fraction()
    groups = defaultdict(Counter)
    for (order, rep), hits in intersections.items():
        mass = sum(Fraction(n, sizes[j]*types[j][1]) for j,n in hits.items())
        assert (mass*G).denominator == 1
        total += mass
        if not levi.intersection(hits):
            delta += mass
            groups[(tuple(sorted(hits.items())), mass)][order] += 1
    assert total == 1
    print("zero families: ((torus id, intersection size),...), weight per",
          "semisimple class incl. all unipotent parts, {order: multiplicity}")
    for (sig,mass), orders in sorted(groups.items()):
        print(sig, str(mass), dict(sorted(orders.items())))
    a,b = delta.as_integer_ratio()
    print("delta =", delta, "325A-89B =", 325*a-89*b)
    return 325*a < 89*b

if not test(8):
    test(32)
```
