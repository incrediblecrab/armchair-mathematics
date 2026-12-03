```python
from collections import Counter, defaultdict, deque
from fractions import Fraction
from itertools import chain
from math import gcd
import numpy as np
import sympy as sp

q, u = 8, 2
I = np.eye(4, dtype=np.int64)
C = np.array([[2,-1,0,0],[-1,2,-2,0],[0,-1,2,-1],[0,0,-1,2]])
S = [I - np.outer(C[:,i], I[i]) for i in range(4)]
F = np.diag([2*u,2*u,u,u]) @ I[::-1]
assert np.array_equal(F @ F, q*I)
assert all(np.array_equal(F @ S[i], S[3-i] @ F) for i in range(4))

W, words, index = [I], [""], {I.tobytes(): 0}
for j, w in enumerate(W):
    for i, s in enumerate(S):
        x = w @ s
        if x.tobytes() not in index:
            index[x.tobytes()] = len(W)
            W.append(x)
            words.append(words[j] + str(i+1))
assert len(W) == 1152
Wa = np.array(W)
reflections = Wa[np.array([round(np.trace(w)) == 2 and np.array_equal(w @ w, I)
                            for w in W])]
assert len(reflections) == 24

# Rational maximal tori are parametrized by F-twisted Weyl classes.
unused = set(range(len(W)))
tori = []
while unused:
    j = min(unused)
    orb, queue = {j}, deque([j])
    while queue:
        w = W[queue.popleft()]
        for i in range(4):
            k = index[(S[i] @ w @ S[3-i]).tobytes()]
            if k not in orb:
                orb.add(k)
                queue.append(k)
    unused -= orb
    tori.append((j, orb))
assert len(tori) == 11

def torus(w):
    a = sp.Matrix(w @ F - I)
    d = abs(int(a.det()))
    generators = np.array(a.adjugate().T.tolist(), dtype=np.int64) % d
    pts, queue = {(0,0,0,0)}, deque([(0,0,0,0)])
    while queue:
        v = queue.popleft()
        for g in generators:
            x = tuple(map(int, (v+g) % d))
            if x not in pts:
                pts.add(x)
                queue.append(x)
    assert len(pts) == d
    return d, pts

def canonical(d, v):
    h = gcd(d, *v)
    d, v = d//h, np.array(v, dtype=np.int64)//h
    a = (Wa @ v) % d
    # Canonical representative in (Q/Z)^4; integer arithmetic only.
    ix = np.lexsort(a[:,::-1].T)[0]
    return (d, *map(int, a[ix]))

# The q+1 parabolic has absolute Levi roots {1,4}. Its two torus
# types are represented by 1 and s1 (F interchanges s1 and s4).
levi = set()
for w in (I, S[0]):
    d, pts = torus(w)
    levi.update(canonical(d,v) for v in pts)

mass = defaultdict(Fraction)
torus_rows = []
for j, orb in tori:
    d, pts = torus(W[j])
    freq = Counter(canonical(d,v) for v in pts)
    z = sum(n for k,n in freq.items() if k not in levi)
    torus_rows.append((words[j] or "1_W", len(orb), d, z))
    for k,n in freq.items():
        mass[k] += Fraction(len(orb)*n, len(W)*d)

# The rational-torus average groups *all* elements by semisimple
# part: each unipotent in C(s) is included in the mass for s.
assert len(mass) == q*q and sum(mass.values()) == 1
G = q**12*(q**6+1)*(q**4-1)*(q**3+1)*(q-1)
P = q**12*(q-1)**2*(q+1)
degree = (q**2+1)*(q**3+1)*(q**6+1)
assert G == P*degree
by_family = Counter()
for k, mu in mass.items():
    d, v = k[0], np.array(k[1:])
    N = int(np.all((reflections @ v - v) % d == 0, axis=1).sum())
    # N is the number of positive roots of C(s); q^N is its
    # number of unipotents by Steinberg's formula.
    c = Fraction(q**N, mu)
    assert c.denominator == 1 and G % c.numerator == 0
    by_family[k not in levi, N, int(c)] += 1

delta = sum(mu for k,mu in mass.items() if k not in levi)
assert delta == sum(Fraction(M*q**N,c)
                    for (zero,N,c),M in by_family.items() if zero)
print("degree, group order:", degree, G)
print("torus rows (word, twisted class size, torus order, zero elements):")
print(*torus_rows, sep="\n")
print("families (line-deranging, positive centralizer roots, |C(s)|, #s-classes):")
print(*[(*k,M) for k,M in sorted(by_family.items())], sep="\n")
print("delta =", delta, "derangements =", delta*G)
print("325*A - 89*B =", 325*delta.numerator-89*delta.denominator)
```
