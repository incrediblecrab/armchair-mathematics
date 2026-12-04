```python
import sympy as sp
from itertools import product

t, x = sp.symbols("t x", positive=True)
def u(x):
    return sp.Matrix([(4-t*t*x*x)/(4+t*t*x*x), 4*t*x/(4+t*t*x*x)])

ue, up, um = u(1), u(x), u(-x)
Y, y = up[1], ue[1]
print("Y-y =", sp.factor(Y-y))
print("unit norm squared =", sp.factor(up.dot(up)))
assert ((y/Y)*(up-um) - (ue-u(-1))).applyfunc(sp.factor) == sp.zeros(2, 1)

# k is the largest odd integer below L/2. Verify L/6 < k < L/2
# symbolically in both residue classes, with m>=1.
m = sp.symbols("m", integer=True, positive=True)
for L, k in [(4*m+1, 2*m-1), (4*m+3, 2*m+1)]:
    print("6k-L, L-2k:", sp.expand(6*k-L), sp.expand(L-2*k))
assert sp.simplify(sp.cot(sp.pi/12) - (2+sp.sqrt(3))) == 0
assert 2+sp.sqrt(3) < 4

# Odd-cycle edge-sum certificate. Between vertices of slopes +x and -x
# take the even-length path. Its alternating edge sums telescope to u_r-u_s.
for L in range(5, 512, 2):
    k = (L-1)//2
    k -= 1-k%2
    phases = [(1+(L-1)*i) % (2*L) for i in range(L)]
    assert set(phases) == set(range(1, 2*L, 2))
    r, s = phases.index(k), phases.index(2*L-k)
    step = 1 if ((s-r) % L) % 2 == 0 else -1
    length = ((s-r)*step) % L
    assert length % 2 == 0 and length > 0
    d = [0]*L
    for j in range(length):
        edge = (r+j*step+(step-1)//2) % L
        d[edge] = (-1)**j
    assert [d[i-1]+d[i] for i in range(L)] == [
        int(i == r)-int(i == s) for i in range(L)]
    if L == 5:
        print("L=5: k, r, s, edge coefficients:", k, r, s, d)
print("Odd-cycle certificates checked for every odd L from 5 through 511.")

# With d scaled by y/Y and zero on even edges, the hubs split with
# weights (1 +/- d)/2. An even edge therefore gets the average hub Bob
# vector, of length |h|/sqrt(h^2+t^2*y^2) for the prescribed Bob vectors.
h = sp.symbols("h", real=True)
even_block_sq = 4*y*y + 4*ue[0]**2*h*h/(h*h+t*t*y*y)
print("Even-edge squared deficit / [4*u_e1^2*t^2*y^2/(h^2+t^2*y^2)] =",
      sp.factor((4-even_block_sq)*(h*h+t*t*y*y)/(4*ue[0]**2*t*t*y*y)))

L, K = 5, 6
scores = []
for tail in product((-1,1), repeat=K+L-1):
    s = (1,)+tail
    cut = sum(c[i] != c[i-1] for c in (s[:K], s[K:]) for i in range(len(c)))
    alt = sum((-1)**i*s[i] for i in range(K))
    scores.append(2*(K*cut+max(abs(K*sum(s)), abs(alt))))
print("Direct classical maximum for L=5:", sp.Rational(max(scores), K))
```
