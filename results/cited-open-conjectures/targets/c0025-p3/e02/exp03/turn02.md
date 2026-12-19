```python
from collections import Counter
from fractions import Fraction
from math import gcd, prod
import numpy as np
from sympy import Matrix

I = np.eye(4, dtype=np.int64)
A = np.array([[2,-1,0,0],[-1,2,-2,0],[0,-1,2,-1],[0,0,-1,2]], dtype=np.int64)
S = []
for i in range(4):
    s = I.copy()
    s[i] -= A[i]
    S.append(s)

def conjugacy_classes(gens):
    seen = {I.tobytes(): I}
    todo = [I]
    while todo:
        a = todo.pop()
        for s in gens:
            b = s @ a
            k = b.tobytes()
            if k not in seen:
                seen[k] = b
                todo.append(b)
    done = set()
    classes = []
    for k, a in seen.items():
        if k in done:
            continue
        orb = {k}
        todo = [a]
        while todo:
            b = todo.pop()
            for s in gens:
                c = s @ b @ s
                key = c.tobytes()
                if key not in orb:
                    orb.add(key)
                    todo.append(c)
        classes.append((a, len(orb)))
        done.update(orb)
    assert sum(n for _, n in classes) == len(seen)
    return np.stack(list(seen.values())), classes

W, wc = conjugacy_classes(S)
L, lc = conjugacy_classes(S[1:])
assert (len(W), len(L)) == (1152, 48)
roots = np.unique(np.concatenate([a @ W for a in A]), axis=0)
assert len(roots) == 48

def rational_points(w):
    M = Matrix((2*w-I).tolist())
    N = abs(int(M.det()))
    adj = np.array(M.adjugate().tolist(), dtype=np.int64)
    todo = [(0,0,0,0)]
    points = set(todo)
    while todo:
        x = todo.pop()
        for col in adj.T:
            y = tuple(map(int, (x+col) % N))
            if y not in points:
                points.add(y)
                todo.append(y)
    assert len(points) == N
    for x in points:
        g = gcd(N, *x)
        yield N//g, tuple(v//g for v in x)

orbit_keys = {}
def ambient_key(d, x):
    if (d, x) not in orbit_keys:
        orbit = set(map(tuple, (W @ x % d).tolist()))
        key = (d, min(orbit))
        orbit_keys.update(((d, y), key) for y in orbit)
    return orbit_keys[d, x]

mass = Counter()
for w, n in wc:
    pts = list(rational_points(w))
    for d, x in pts:
        mass[ambient_key(d, x)] += Fraction(n, len(W)*len(pts))
assert len(mass) == 2**4 and sum(mass.values()) == 1
hit = {ambient_key(d, x) for w, _ in lc for d, x in rational_points(w)}
assert hit <= mass.keys()
size = 2**24 * prod(2**i-1 for i in (2,6,8,12))
print("ambient semisimple classes:", len(mass), "hit by Levi:", len(hit))
classes = []
for d, x in sorted(mass.keys()-hit):
    r = roots[(roots @ x) % d == 0]
    transport = W[np.all((2*(W @ x)-x) % d == 0, axis=1)]
    split_derived = any(np.all(r @ w == r) for w in transport)
    num_unip = 2**len(r)
    centralizer = Fraction(num_unip, 1)/mass[d, x]
    assert centralizer.denominator == 1
    C = int(centralizer)
    print("order", d, "representative", x, "/", d, "roots", len(r),
          "split derived group", split_derived, "|C|", C, "mass", mass[d, x])
    assert split_derived and len(r) in (0, 2, 6)
    if len(r) == 6:
        assert Matrix(r.tolist()).rank() == 2 and C == d*168
        unip_classes = [(1,1),(2,21),(4,42)]  # GL3(2)
    elif len(r) == 2:
        assert C == d*6
        unip_classes = [(1,1),(2,3)]  # GL2(2)
    else:
        unip_classes = [(1,1)]
    assert sum(k for _, k in unip_classes) == num_unip
    for u, k in unip_classes:
        assert size % C == 0
        classes.append((d*u, C//k, size//C*k))
print("missed classes (element order, centralizer order, class size):")
for row in sorted(classes):
    print(*row)
D = sum(k for _,_,k in classes)
assert Fraction(D, size) == sum(mass[key] for key in mass.keys()-hit)
print("class count", len(classes), "D", D, "|G|", size, "delta", Fraction(D,size),
      "325D-89|G|", 325*D-89*size)
```
