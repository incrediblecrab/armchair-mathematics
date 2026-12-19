```python
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import product
from math import gcd, isqrt, prod
import numpy as np
from sympy import Matrix
from sympy.matrices.normalforms import hermite_normal_form

I = np.eye(4, dtype=np.int64)
A = np.array([[2,-1,0,0],[-1,2,-2,0],[0,-1,2,-1],[0,0,-1,2]], dtype=np.int64)
S = []
for i in range(4):
    s = I.copy()
    s[i] -= A[i]
    S.append(s)
tau = I[::-1] @ np.diag([1,1,2,2])
W = [I]
seen = {I.tobytes()}
for w in W:
    for s in S:
        v = s @ w
        if v.tobytes() not in seen:
            W.append(v)
            seen.add(v.tobytes())
assert len(W) == 1152
roots = np.array(sorted({tuple(r @ w) for r in A for w in W}), dtype=np.int64)
assert len(roots) == 48

def types(twist):
    rem = {(w @ twist).tobytes() for w in W}
    out = []
    while rem:
        x = np.frombuffer(rem.pop(), dtype=np.int64).reshape(4,4)
        orb = [x]
        for y in orb:
            for s in S:
                z = s @ y @ s
                if z.tobytes() in rem:
                    rem.remove(z.tobytes())
                    orb.append(z)
        out.append((x,len(orb)))
    assert sum(m for _,m in out) == len(W)
    return out

def alcove(v, d):
    v = v.copy() % d
    for _ in range(150):
        changed = False
        for i in range(4):
            h = v @ A[i]
            neg = h < 0
            if np.any(neg):
                v[neg,i] -= h[neg]
                changed = True
        b = v[:,0] - d  # highest root in simple-coroot coordinates
        pos = b > 0
        if np.any(pos):
            v[pos] -= b[pos,None] * np.array([2,3,2,1])
            changed = True
        if not changed:
            break
    else:
        raise ArithmeticError("alcove reduction failed")
    out = []
    for row in v.tolist():
        g = gcd(d,*row)
        out.append((d//g, *(a//g for a in row)))
    return out

def torus_classes(x):
    k = Matrix((x-I).tolist())
    det = int(k.det())
    d = abs(det)
    h = hermite_normal_form(k)
    reps = np.array(list(product(*(range(int(h[i,i])) for i in range(4)))),
                    dtype=np.int64)
    assert len(reps) == d and d % 2
    adj = np.array(k.adjugate().tolist(), dtype=np.int64)
    v = (reps @ adj.T * (1 if det > 0 else -1)) % d
    assert len(set(map(tuple,v))) == d and np.all((v @ (x-I).T) % d == 0)
    return Counter(alcove(v,d)), d

split, ree = types(I), types(tau)
for q in (2,8):
    allowed = set()
    for x,_ in ree:
        keys,_ = torus_classes(isqrt(q//2)*x)
        allowed.update(keys)
    mass = defaultdict(Fraction)
    for x,m in split:
        keys,d = torus_classes(q*x)
        for k,n in keys.items():
            mass[k] += Fraction(m*n,len(W)*d)
    assert len(allowed) == q*q and len(mass) == q**4
    assert allowed <= mass.keys() and sum(mass.values()) == 1

    G = q**24 * prod(q**i-1 for i in (2,6,8,12))
    B = sum(v for k,v in mass.items() if k not in allowed)
    print("q =",q,"hit/missed semisimple classes:",len(allowed),len(mass)-len(allowed))
    print("D from missed semisimple parts:",B*G,"of",G,
          "; exact lower bound:",B,"; margin:",B-Fraction(89,325))
    if q == 2:
        print("order; alcove numerator in simple-coroot basis; |C_G(s)|; mass; meets full Ree")
        for (d,*v),m in sorted(mass.items()):
            nr = np.count_nonzero((roots @ v) % d == 0)
            assert nr % 2 == 0
            c = Fraction(q**int(nr),1)/m
            assert c.denominator == 1 and G % c.numerator == 0
            print(d,tuple(v),c,m,(d,*v) in allowed)
```
