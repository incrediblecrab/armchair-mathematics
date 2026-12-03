```python
from collections import Counter, defaultdict
from fractions import Fraction
from math import gcd, isqrt, lcm, prod
from shutil import which
import numpy as np
from sympy import Matrix, ZZ, divisors, totient
from sympy.matrices.normalforms import smith_normal_form

I = np.eye(4, dtype=np.int64)
A = np.array([[2,-1,0,0],[-1,2,-2,0],[0,-1,2,-1],[0,0,-1,2]])
S = []
for i in range(4):
    s = I.copy()
    s[i] -= A[i]
    S.append(s)

tau = I[::-1] @ np.diag([1,1,2,2])
assert np.array_equal(tau @ tau, 2*I)
assert all(np.array_equal(tau @ S[i], S[3-i] @ tau) for i in range(4))

W = {I.tobytes(): I}
queue = [I]
for w in queue:
    for s in S:
        v = s @ w
        if v.tobytes() not in W:
            W[v.tobytes()] = v
            queue.append(v)
assert len(W) == 1152

def torus_types(twist):
    remaining = {(w @ twist).tobytes() for w in W.values()}
    types = []
    while remaining:
        key = remaining.pop()
        x = np.frombuffer(key, dtype=np.int64).reshape(4,4)
        orbit = [x]
        for y in orbit:
            for s in S:
                z = s @ y @ s
                k = z.tobytes()
                if k in remaining:
                    remaining.remove(k)
                    orbit.append(z)
        types.append((x, len(orbit)))
    assert sum(m for _,m in types) == len(W)
    return types

def invariants(x, scale):
    d = smith_normal_form(Matrix((I-scale*x).tolist()), domain=ZZ)
    return tuple(abs(int(d[i,i])) for i in range(4))

split = torus_types(I)
ree = torus_types(tau)
for q in (2,8):
    ree_exponents = {lcm(*invariants(x,isqrt(q//2))) for x,_ in ree}
    allowed = {int(d) for e in ree_exponents for d in divisors(e)}
    # Every odd-order Ree element belongs to a rational maximal torus.
    # Average the torus order distribution over W to obtain the exact
    # distribution of the order of the ambient semisimple part.
    mass = defaultdict(Fraction)
    for x,m in split:
        inv = invariants(x,q)
        counts = {}
        for d in sorted(map(int,divisors(lcm(*inv)))):
            counts[d] = prod(gcd(d,a) for a in inv) - sum(
                n for e,n in counts.items() if d%e == 0)
        assert sum(counts.values()) == prod(inv)
        for d,n in counts.items():
            mass[d] += Fraction(m*n, len(W)*prod(inv))
    assert sum(mass.values()) == 1
    missed = {d:v for d,v in sorted(mass.items()) if d not in allowed and v}
    B = sum(missed.values(), Fraction())
    G = q**24 * prod(q**i-1 for i in (2,6,8,12))
    H = q**12 * (q**6+1)*(q**4-1)*(q**3+1)*(q-1)
    assert (B*G).denominator == 1
    print("q, degree, |G|, |H|:", q,G//H,G,H)
    print("Ree torus exponents:",sorted(ree_exponents))
    print("certified missed odd-part orders:",list(missed))
    if q == 2:
        print("missed masses:",{d:str(v) for d,v in missed.items()})
        print("unresolved masses:",{d:str(mass[d]) for d in sorted(allowed)})
    print("certified D >= ",B*G,"; delta >= ", B,
          "; margin above target =",B-Fraction(89,325))
print("GAP available:", bool(which("gap")))
```
