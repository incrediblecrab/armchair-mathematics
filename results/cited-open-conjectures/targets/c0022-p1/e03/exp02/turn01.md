```python
from collections import Counter, deque
from fractions import Fraction
import sympy as sp

# Low 11 bits encode F_2[X]/(X^11+X^2+1); bit 11 is the parity coordinate.
def times_x(a):
    a <<= 1
    return a ^ 0x805 if a & 0x800 else a

h = 1
steps = []
for _ in range(23):
    steps.append(0x800 | h)
    for _ in range(89):
        h = times_x(h)
assert h == 1 and len(set(steps)) == 23

N = 4096
dist = [-1] * N
dist[0] = 0
queue = deque([0])
while queue:
    v = queue.popleft()
    for s in steps:
        w = v ^ s
        if dist[w] == -1:
            dist[w] = dist[v] + 1
            queue.append(w)
assert -1 not in dist
d = max(dist)
shell = [[v for v in range(N) if dist[v] == i] for i in range(d + 1)]
rows = []
for i, layer in enumerate(shell):
    triples = set()
    for v in layer:
        counts = Counter(dist[v ^ s] - i for s in steps)
        triples.add((counts[-1], counts[0], counts[1]))
    assert len(triples) == 1
    rows.append(triples.pop())

# Walsh characters diagonalize this XOR Cayley graph exactly.
def walsh(values):
    a = list(values)
    h = 1
    while h < len(a):
        for start in range(0, len(a), 2*h):
            for j in range(start, start+h):
                a[j], a[j+h] = a[j] + a[j+h], a[j] - a[j+h]
        h *= 2
    return a

step_set = set(steps)
eig = walsh([int(v in step_set) for v in range(N)])
k, theta = sorted(set(eig), reverse=True)[:2]
mult = eig.count(theta)
# Normalized projector entry at (0,v) is the mean of the theta-characters at v.
kernel = walsh([int(e == theta) for e in eig])
u = []
for layer in shell:
    vals = {Fraction(kernel[v], mult) for v in layer}
    assert len(vals) == 1
    u.append(vals.pop())
for i, (c, a, b) in enumerate(rows):
    assert theta*u[i] == (c*u[i-1] if c else 0) + a*u[i] + (b*u[i+1] if b else 0)

print("factor shell sizes:", [len(layer) for layer in shell])
print("factor (back,within,forward):", rows)
print("factor spectrum (value,multiplicity):", sorted(Counter(eig).items(), reverse=True))
print("factor cosines:", list(map(str, u)))
print("factor scores:", [str(i*i*(1-u[1])/(1-u[i])) for i in range(1, d+1)])
rep = [layer[0] for layer in shell]
print("least vertex mask by depth:", list(map(hex, rep)))

# Verify explicit shell-four witnesses by enumerating their product neighbors.
def product_back(v):
    depth = sum(dist[x] for x in v)
    return sum(depth - dist[x] + dist[x ^ s] == depth-1 for x in v for s in steps)

for v in [(rep[4], 0), (rep[3], rep[1])]:
    print("square witness:", tuple(map(hex, v)), "depth:", sum(dist[x] for x in v),
          "back:", product_back(v))

# Cartesian adjacency is a Kronecker sum. Its second eigenspace uses
# one theta-factor and constant factors elsewhere, so its cosine is the mean.
n = sp.symbols("n", integer=True, positive=True)
D = d*n
delta = (1-sp.Rational(u[1]))/n
cos = [sp.factor(((n-t)*sp.Rational(u[d]) + t*sp.Rational(u[d-1]))/n)
       for t in range(3)]
Q = [sp.factor(delta*(D-t)**2/(1-cos[t])) for t in range(3)]
print("product diameter, valency, second eigenvalue:", D, k*n, k*n-(k-theta))
print("cosines at D,D-1,D-2 (split defects):", cos)
print("normalized drops:", [sp.factor((cos[t+1]-cos[t])/(1-cos[0])) for t in range(2)])
print("pair scores at D,D-1,D-2:", Q)
print("n=2 scores:", [q.subs(n, 2) for q in Q])
m = sp.symbols("m", nonnegative=True, integer=True)
for t in (0, 1):
    diff = sp.factor(Q[2]-Q[t])
    num, den = sp.fraction(sp.cancel(diff.subs(n, m+2)))
    assert all(c > 0 for p in (num, den) for c in sp.Poly(p, m).all_coeffs())
    print(f"Q(D-2)-Q(D-{t}):", diff, "; numerator/denominator at n=m+2:", num, den)
```
