```python
from collections import Counter, defaultdict
from fractions import Fraction
from math import gcd, isqrt
import numpy as np
from sympy import Matrix

# Independent complement check: enumerate only the two tori of the Levi.
# Compute pi(s) by counting centralizer orbits of fixed cosets. Check that
# each orbit has odd size, so every commuting 2-element fixes a coset in it.
I = np.eye(4, dtype=np.int64)
A = np.array([[2,-1,0,0],[-1,2,-2,0],[0,-1,2,-1],[0,0,-1,2]])
D = np.fliplr(I) @ np.diag([1,1,2,2])
S = [I - np.outer(I[i], A[i]) for i in range(4)]
W, seen = [I], {I.tobytes()}
for w in W:
    for s in S:
        x = w @ s
        if x.tobytes() not in seen:
            W.append(x)
            seen.add(x.tobytes())
W = np.array(W)
V = np.array([I, S[0], S[3], S[0] @ S[3]])
eta = np.array(Matrix(A.tolist()).inv() * Matrix([1]*4), dtype=np.int64).ravel()
assert np.all(A @ eta == 1) and len(W) == 1152
R = np.unique(np.vstack([a @ W for a in A]), axis=0)
R = R[R @ eta > 0]
RL = A[[0,3]]

def points(F):
    M = Matrix((F-I).tolist())
    d = abs(int(M.det()))
    adj = M.adjugate()
    gens = [tuple(int(adj[i,j]) % d for i in range(4)) for j in range(4)]
    queue = [(0,0,0,0)]
    visited = set(queue)
    for x in queue:
        for a in gens:
            y = tuple((v+t) % d for v,t in zip(x,a))
            if y not in visited:
                visited.add(y)
                queue.append(y)
    assert len(queue) == d
    for v in queue:
        h = gcd(d,*v)
        yield d//h, np.array(v)//h

def orbit(group, v, e):
    x = (group @ v) % e
    return (e, int((((x[:,0]*e+x[:,1])*e+x[:,2])*e+x[:,3]).min()))

def centralizer(group, roots, q, F, v, e):
    H = group[np.all((group @ v - v) % e == 0, axis=1)]
    pos = roots[(roots @ v) % e == 0]
    # Choose the unique inner Weyl twist of F preserving this chamber.
    good = H[np.all((H @ (F @ eta)) @ pos.T > 0, axis=1)]
    assert len(good) == 1
    B = good[0] @ F
    T = abs(int(Matrix((B-I).tolist()).det()))
    rational = H[np.all(H @ B == B @ H, axis=(1,2))]
    lengths = np.sum((rational @ eta) @ pos.T < 0, axis=1)
    assert len(pos) % 2 == 0 and all(lengths % 2 == 0)
    U = q**(len(pos)//2)
    order = T * U * sum(q**(int(k)//2) for k in lengths)
    assert (order//U) % 2 == 1
    return order, U

def check(q, expected):
    m = isqrt(q//2)
    assert 2*m*m == q
    lseen, data, orbits = set(), {}, defaultdict(list)
    for w in (I, S[0]):
        F = w @ (m*D)
        for e,v in points(F):
            lk = orbit(V,v,e)
            if lk in lseen:
                continue
            lseen.add(lk)
            gk = orbit(W,v,e)
            cg, ug = centralizer(W,R,q,F,v,e)
            cl, ul = centralizer(V,RL,q,F,v,e)
            assert ug % ul == 0
            cp = cl * (ug//ul)
            assert cg % cp == 0 and (cg//cp) % 2 == 1
            orbits[gk].append(cg//cp)
            assert data.setdefault(gk,(cg,ug)) == (cg,ug)
    degree = sum(orbits[1,0])
    assert degree == (q*q+1)*(q**3+1)*(q**6+1)
    assert data[1,0][0] == q**12*(q**6+1)*(q**4-1)*(q**3+1)*(q-1)
    # Steinberg's unipotent count: ug^2 unipotents in the centralizer.
    nonzeros = sum(Fraction(u*u,c) for c,u in data.values())
    delta = 1 - nonzeros
    assert delta == expected
    print("q =", q, "pi(1) =", degree, "positive semisimple fibers =", len(data))
    print("pi(s) -> number of positive semisimple fibers:",
          dict(sorted(Counter(map(sum,orbits.values())).items())))
    print("all fixed-coset centralizer orbits odd; nonzero mass =", nonzeros,
          "; exact complementary delta =", delta)

check(8, Fraction(200343287,323749075))
check(32, Fraction(88816287710555876,132238634036705625))
```
