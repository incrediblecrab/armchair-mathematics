```python
from collections import Counter, deque
import sympy as s

# Encode (x,p) as x + 2048*p; addition is XOR.
def times_z(x):
    y = x << 1
    return y ^ 0x805 if y & 0x800 else y

H, h = [], 1
for _ in range(23):
    H.append(h)
    for _ in range(89):
        h = times_z(h)
assert h == 1 and len(set(H)) == 23
steps = [2048 + h for h in H]

dist = {0: 0}
q = deque([0])
while q:
    x = q.popleft()
    for g in steps:
        y = x ^ g
        if y not in dist:
            dist[y] = dist[x] + 1
            q.append(y)
assert len(dist) == 4096
layers = [[x for x in dist if dist[x] == i] for i in range(max(dist.values()) + 1)]
rep = [min(L) for L in layers]

def inward(x):
    return sum(dist[x ^ g] == dist[x] - 1 for g in steps)

counts = [{inward(x) for x in L} for L in layers]
assert all(len(C) == 1 for C in counts)
print("Factor layer sizes and inward counts:", [(len(L), min(C)) for L, C in zip(layers, counts)])

# Check the two product witnesses directly, without constructing the product.
for x, y in [(rep[4], 0), (rep[3], rep[1])]:
    r = dist[x] + dist[y]
    c = sum(dist[x ^ g] + dist[y] == r - 1 for g in steps)
    c += sum(dist[x] + dist[y ^ g] == r - 1 for g in steps)
    print("Product vertex, distance from (0,0), inward count:", (x, y), r, c)

# Exact character spectrum and normalized second-eigenspace projector kernel.
def chi(a, x):
    return 1 - 2 * ((a & x).bit_count() % 2)

eig = [sum(chi(a, g) for g in steps) for a in range(4096)]
theta = sorted(set(eig), reverse=True)[1]
chars = [a for a, v in enumerate(eig) if v == theta]
print("Factor spectrum:", sorted(Counter(eig).items(), reverse=True))
u = []
for L in layers:
    vals = {sum(chi(a, x) for a in chars) for x in L}
    assert len(vals) == 1
    u.append(s.Rational(vals.pop(), len(chars)))
print("Factor cosines:", u)
R = {i: i*i*(1-u[1])/(1-u[i]) for i in range(1, len(u))}
print("Factor scores; unique maximizer:", R, [i for i in R if R[i] == max(R.values())])

# Product adjacency eigenvalues add. Its second eigenspace has exactly one
# second-eigenspace factor, so its normalized kernel averages the n kernels.
n = s.symbols("n", integer=True, positive=True)
d = 7*n
K0 = u[7]
K1 = K0 + (u[6]-u[7])/n
K2split = K0 + 2*(u[6]-u[7])/n
K2single = K0 + (u[5]-u[7])/n
print("Product k, theta_1, d(1-theta_1/k):",
      23*n, 23*(n-1)+theta, s.cancel(d*(23-theta)/(23*n)))
print("K_d, K_(d-1), K_(d-2) split, K_(d-2) single:", K0, K1, K2split, K2single)
print("Same-layer kernel discrepancy:", s.factor(K2split-K2single))
M1 = s.expand((d-2)**2*(1-K1) - (d-1)**2*(1-K2split))
M0 = s.expand((d-2)**2*(1-K0) - d**2*(1-K2split))
print("Split-pair margins against d-1 and d:", M1, M0)
m = s.symbols("m", nonnegative=True)
for M in [M1, M0]:
    P = s.Poly(s.cancel(23*n*M).subs(n, m+2), m)
    assert all(c > 0 for c in P.all_coeffs())
    print("Positive certificate 23*n*margin at n=m+2:", P.as_expr())
```
