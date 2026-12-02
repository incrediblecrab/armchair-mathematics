```python
from collections import Counter, defaultdict
from fractions import Fraction
from math import factorial, gcd

# x counts ee, y counts oe, z counts all odd-outdegree vertices.
def D(F):
    H = defaultdict(int)
    for (x, y, z), c in F.items():
        if x: H[x-1, y+1, z+1] += x*c
        if y: H[x+1, y-1, z+1] += y*c
        if z: H[x+1, y+1, z-1] += z*c
    return H

def Dpow(F, k):
    for _ in range(k):
        F = D(F)
    return F

def B2(F):
    H = D(D(F))
    for (x, y, z), c in F.items():
        if y+z: H[x+2, y, z] += (y+z)*c
        if x+z: H[x, y+2, z] += (x+z)*c
        if x+y: H[x, y, z+2] += (x+y)*c
    assert all(c % 2 == 0 for c in H.values())
    return {k: c//2 for k, c in H.items()}

# Ascending coefficients. Divide only by positive content to retain Sturm signs.
def primitive(p):
    while p and not p[-1]:
        p.pop()
    if not p:
        return []
    g = gcd(*p)
    return [v//g for v in p]

def negrem(A, B):
    r = A[:]
    while len(r) >= len(B):
        shift = len(r) - len(B)
        h, k = abs(B[-1]), r[-1] * (1 if B[-1] > 0 else -1)
        g = gcd(h, k)
        h, k = h//g, k//g
        r = [h*u for u in r]
        for j, v in enumerate(B):
            r[j+shift] -= k*v
        while r and not r[-1]:
            r.pop()
    return primitive([-u for u in r])

def chain(p):
    s = [primitive(p[:])]
    if len(p) > 1:
        s.append(primitive([j*p[j] for j in range(1, len(p))]))
        while True:
            r = negrem(s[-2], s[-1])
            if not r:
                break
            s.append(r)
    return s

def exact_quotient(p, g):
    r = p[:]
    q = [0]*(len(p)-len(g)+1)
    for j in reversed(range(len(q))):
        q[j], rem = divmod(r[j+len(g)-1], g[-1])
        assert rem == 0
        for k, v in enumerate(g):
            r[j+k] -= q[j]*v
    assert not any(r)
    return primitive(q)

def variations(signs):
    return sum(a != b for a, b in zip(signs, signs[1:]))

def sturm(p):
    s = chain(p)
    if len(s[-1]) > 1:
        s = chain(exact_quotient(s[0], s[-1]))
        assert len(s[-1]) == 1
    minus_inf = [(f[-1]*(-1)**(len(f)-1) > 0) for f in s]
    plus_inf = [(f[-1] > 0) for f in s]
    zero_left = [next(v*(-1)**j > 0 for j, v in enumerate(f) if v) for f in s]
    return (len(s[0])-1, variations(minus_inf),
            variations(zero_left), variations(plus_inf))

prefix = [{(1, 0, 0): 1}]
for _ in range(37):
    prefix.append(D(prefix[-1]))

for N in (24, 25, 40, 41):
    stats = Counter()
    closest = None
    expected = None
    example = None
    for a in range(2, N-3):
        b = N-2-a
        F = Dpow(B2(prefix[a]), b)
        assert 2*(a+2)*sum(F.values()) == factorial(N)*(a+4)
        if expected is not None:
            assert F == expected, ("commutator", N, a)
        if b > 2:
            delta = Dpow({(x+1, y+1, z+1): (a+1)*c
                          for (x,y,z), c in prefix[a].items()}, b-1)
            assert all(k in F and c <= F[k] for k, c in delta.items())
            expected = {k: c-delta.get(k, 0) for k, c in F.items()
                        if c != delta.get(k, 0)}
        rows = defaultdict(Counter)
        for (x,y,z), c in F.items():
            assert x+y+z == N+1
            rows[x//2][y//2] += c
        stats["placements"] += 1
        for i, row in sorted(rows.items()):
            d = max(row)
            p = [row[j] for j in range(d+1)]
            stats["rows"] += 1
            stats["degree_sum"] += d
            stats["constants"] += (d == 0)
            for j in range(1, d):
                L = p[j]**2*j*(d-j)
                R = p[j-1]*p[j+1]*(j+1)*(d-j+1)
                stats["Newton_tests"] += 1
                if R:
                    candidate = (Fraction(L, R), a, b, i, j)
                    if closest is None or candidate < closest:
                        closest = candidate
                if L < R:
                    if not stats["Newton_failures"]:
                        print("NEWTON FAILURE (N,a,b,i,j), coefficients, L,R:",
                              (N,a,b,i,j), p, L, R, flush=True)
                    stats["Newton_failures"] += 1
            sd, vm, vz, vp = sturm(p)
            stats["distinct_negative_roots"] += vm-vz
            stats["nonsquarefree_rows"] += (sd != d)
            if vm-vp != sd:
                if not stats["nonreal_rows"]:
                    print("STURM FAILURE (N,a,b,i), coefficients,",
                          "(squarefree degree,V(-inf),V(0-),V(+inf)):",
                          (N,a,b,i), p, (sd,vm,vz,vp), flush=True)
                stats["nonreal_rows"] += 1
            if N == 41 and b == 2 and d == 4:
                example = (a,b,i,gcd(*p),primitive(p[:]),(sd,vm,vz,vp))
    print("N =", N, dict(stats), "nonreal rows =", stats["nonreal_rows"],
          "\nminimum normalized Newton ratio and (a,b,i,j):", closest, flush=True)
    if example:
        print("sample (a,b,i,content,primitive row,Sturm data):", example)
```
