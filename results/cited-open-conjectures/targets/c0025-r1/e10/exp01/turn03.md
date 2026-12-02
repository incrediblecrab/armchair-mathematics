```python
from collections import Counter, defaultdict
from fractions import Fraction as F
from math import prod
import numpy as np
from sympy import Matrix

# Try to distinguish the two 7-line types by a small, independently
# checkable invariant: the number of roots trivial on the line.
I = np.eye(6, dtype=np.int16)
C = 2*I
for i,j in [(0,2),(2,3),(3,4),(4,5),(1,3)]:
    C[i,j] = C[j,i] = -1
S = []
for i in range(6):
    s = I.copy()
    s[i] -= C[i]
    S.append(s)

def orbit(a, step):
    todo = [a]
    seen = {a.tobytes()}
    while todo:
        a = todo.pop()
        for s in S:
            b = step(a,s)
            key = b.tobytes()
            if key not in seen:
                seen.add(key)
                todo.append(b)
    return seen

W = orbit(I, lambda a,s: a@s)
roots = np.array([np.frombuffer(k, dtype=I.dtype)
                  for k in orbit(C[0], lambda a,s: a@s)])
assert (len(W),len(roots)) == (51840,72)
v = np.arange(1,7**6)[:,None] // (7**np.arange(6)) % 7
v = v[v[np.arange(len(v)), (v!=0).argmax(axis=1)] == 1]

mass = defaultdict(F)
rows = []
while W:
    w = np.frombuffer(next(iter(W)), dtype=I.dtype).reshape(6,6)
    cl = orbit(w,lambda a,s:s@a@s)
    W.difference_update(cl)
    A = I + 2*w
    t = abs(int(Matrix(A.tolist()).det()))
    c = 51840 // len(cl)
    primes = [p for p in (7,17,19) if t%p==0]
    if not primes:
        continue
    assert len(primes)==1
    p, = primes
    if p == 7:
        lines = v[np.all(v@A.T % 7 == 0,axis=1)]
        q = 1+6*len(lines)
        assert t%q==0 and t//q%7!=0
        counts = Counter(np.count_nonzero(lines@roots.T%7 == 0,axis=1).tolist())
        for r,n in counts.items():
            mass[("7-part",r)] += F(6*n,c*q)
        rows.append((p,t,c,sorted(counts.items())))
    else:
        assert t%p**2 != 0
        mass[("prime",p)] += F(p-1,c*p)
        rows.append((p,t,c,[]))

print("p, torus order upstairs, Weyl centralizer, (vanishing roots, lines):")
for row in sorted(rows):
    print(row)
print("Jordan-stratum masses:", sorted(mass.items()))
prime_mass = mass[("prime",17)] + mass[("prime",19)]
seven = [x for (kind,r),x in mass.items() if kind=="7-part"]
bound = prime_mass + sum(seven) - max(seven)
G = 2**36 * prod(2**d-(-1)**d for d in (2,5,6,8,9,12))//3
D = bound*G
assert D.denominator == 1
print("Lower bound:",bound,"certified count:",D,"margin:",325*D-89*G)
```
