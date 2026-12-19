```python
from collections import Counter, defaultdict
from fractions import Fraction
from math import gcd, isqrt
import numpy as np
from sympy import Matrix

# Resolve the zero Jordan fibers into individual conjugacy classes.
I = np.eye(4, dtype=np.int64)
A = np.array([[2,-1,0,0],[-1,2,-2,0],[0,-1,2,-1],[0,0,-1,2]])
D = np.fliplr(I) @ np.diag([1,1,2,2])
S = [I - np.outer(I[i], A[i]) for i in range(4)]
W, V, index = [I], [I], {I.tobytes(): 0}
for i, w in enumerate(W):
    for s in S:
        x = w @ s
        if x.tobytes() not in index:
            index[x.tobytes()] = len(W)
            W.append(x)
            V.append(s @ V[i])
W = np.array(W)
assert len(W) == 1152
R = np.unique(np.vstack([a @ W for a in A]), axis=0)
assert len(R) == 48
tw_inv = (D @ np.array(V) @ D) // 2
types, owner = [], {}
for i, w in enumerate(W):
    if i not in owner:
        orb = {index[x.tobytes()] for x in W @ w @ tw_inv}
        assert not orb.intersection(owner)
        owner.update(dict.fromkeys(orb, len(types)))
        types.append((w, len(W)//len(orb)))
levi = {owner[0], owner[index[S[0].tobytes()]]}
assert len(types) == 11 and len(levi) == 2

def points(M):
    b = Matrix(M.tolist())
    d = abs(int(b.det()))
    adj = b.adjugate()
    gens = [tuple(int(adj[i,j]) % d for i in range(4)) for j in range(4)]
    queue = [(0,0,0,0)]
    seen = set(queue)
    for x in queue:
        for a in gens:
            y = tuple((v+t) % d for v,t in zip(x,a))
            if y not in seen:
                seen.add(y)
                queue.append(y)
    assert len(queue) == d
    return d, queue

def run(q):
    m = isqrt(q//2)
    assert 2*m*m == q
    G = q**12 * (q**6+1) * (q**4-1) * (q**3+1) * (q-1)
    degree = sum(q**(2*((k+1)//2)+k//2) for k in range(8))
    assert degree == (q*q+1)*(q**3+1)*(q**6+1)
    assert G == degree*q**12*(q-1)**2*(q+1)
    matrices = [w @ (m*D) - I for w,c in types]
    sizes, cache, reps = [], {}, {}
    hits = defaultdict(Counter)
    for j,M in enumerate(matrices):
        d, vs = points(M)
        sizes.append(d)
        for v in vs:
            h = gcd(d,*v)
            e, v = d//h, tuple(x//h for x in v)
            if (e,v) not in cache:
                imgs = (W @ np.array(v)) % e
                enc = ((imgs[:,0]*e+imgs[:,1])*e+imgs[:,2])*e+imgs[:,3]
                cache[e,v] = e,int(enc.min())
            key = cache[e,v]
            reps.setdefault(key, (j,v))
            hits[key][j] += 1
    assert len(hits) == q*q

    regular, suzuki = defaultdict(Counter), defaultdict(Counter)
    zero_weight = Fraction()
    sz = q*q*(q*q+1)*(q-1)
    for key, counts in hits.items():
        if levi.intersection(counts):
            continue
        e = key[0]
        j,v = reps[key]
        roots = R[(R @ np.array(v)) % e == 0]
        if len(roots) == 0:
            # Regular semisimple: no nonidentity commuting unipotents.
            assert len(counts) == 1
            d = sizes[j]
            regular[d][e] += 1
            centralizers = (d,)
        else:
            # The root subsystem of the connected centralizer is B2.
            b = Matrix(roots.tolist())
            assert len(roots) == 8 and b.rank() == 2
            # The order of its central torus is det(F-1) on the
            # common kernel of the roots; no lattice basis is needed.
            U = Matrix.hstack(*b.nullspace())
            J = list(U.T.rref()[1])
            MU = Matrix(matrices[j].tolist())*U
            restriction = U[J,:].inv()*MU[J,:]
            assert U*restriction == MU
            z = abs(int(restriction.det()))
            assert z in (q+1-2*m, q+1+2*m)
            suzuki[z][e] += 1
            # The four unipotent classes of Sz(q) have orders 1,2,4,4.
            centralizers = tuple(z*c for c in (sz,q*q,2*q,2*q))
        assert all(G % c == 0 for c in centralizers)
        weight = sum(Fraction(1,c) for c in centralizers)
        torus_weight = sum(Fraction(n,sizes[k]*types[k][1]) for k,n in counts.items())
        assert weight == torus_weight
        zero_weight += weight

    print("q =",q,"degree =",degree)
    print("Regular zeros: |C_G(g)| -> {element order: number of classes}")
    for d, orders in sorted(regular.items()):
        print(d, dict(sorted(orders.items())))
    print("Nonregular zeros: z, {semisimple order: number of fibers},",
          "four centralizer orders PER fiber (unipotent orders 1,2,4,4)")
    for z, orders in sorted(suzuki.items()):
        print(z, dict(sorted(orders.items())), tuple(z*c for c in (sz,q*q,2*q,2*q)))
    nz = sum(sum(c.values()) for c in regular.values()) + 4*sum(sum(c.values()) for c in suzuki.values())
    a,b = zero_weight.as_integer_ratio()
    print("zero classes =",nz,"delta =",zero_weight,"325A-89B =",325*a-89*b)

run(8)
run(32)
```
