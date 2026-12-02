```python
import sympy as sp
from math import prod
from sympy.polys.fields import field

# With one-based indexing, e[2i-1]=a_i and e[2i]=-a_{i+1}.
# S(a_i) changes state (x_{2i},x_{2i-1}) to (x_{2i},x_{2i-2}).
z, a, b = sp.symbols("z a b", nonzero=True)
def T(w, x):
    return sp.Matrix([[x, -w], [1, 0]])
def S(w):
    return sp.Matrix([[1, 0], [-1/w, z/w]])

defect = (S(b)*T(b, z)*T(-b, z) - T(-a*b, z**2)*S(a)).applyfunc(sp.cancel)
assert defect == sp.zeros(2)
print("Local intertwining defect:", defect.tolist(), "det S(a):", S(a).det())
print("The S factors telescope around the cycle; the monodromies are conjugate over F_q(z).")

K, t = field("t", sp.QQ)
O, I = K.zero, K.one
f = (t, I, -I, t/(t+1), -t*(t+2)/(t+1))
m = len(f)
A = [prod((f[(i+j) % m] for j in range(0, m, 2)), start=I) for i in range(m)]
e = [w for i in range(m) for w in (A[i], -A[(i+1) % m])]
assert all(A[i]*A[(i+1) % m] == prod(f)*f[i] for i in range(m))

def matching_sums(weights):
    n = len(weights)
    sums = [O for _ in range(n//2+1)]
    for mask in range(1 << n):
        if mask & ((mask << 1) | (mask >> (n-1))):
            continue
        sums[mask.bit_count()] += prod(
            (w for i, w in enumerate(weights) if mask & (1 << i)), start=I)
    return sums

def show(seq):
    return tuple(sp.factor(x.as_expr()) for x in seq)

for name, weights in (("f", f), ("e", e)):
    sums = matching_sums(weights)
    print(name, "cyclic matching sums by size:", show(sums))
    assert sums == [I] + [O]*(len(weights)//2)

h = [I]
for w in e[:-1]:
    h.append(I/(w*h[-1]))
assert e[-1]*h[-1]*h[0] == -I
print("a:", show(A))
print("h:", show(h))
word = h + [-x for x in h]

# Replay the actual incidence equations, not the transfer recurrence.
k = 16
L, R = [O]*(k+1), [O]*(k+1)
vertices = []
def rhs(l, r, i):
    return r[0]*l[i-2] if i % 4 in (2, 3) else l[0]*r[i-2]

for j, delta in enumerate(word):
    left = j % 2 == 0
    moving, fixed = (L, R) if left else (R, L)
    moving[0] += delta
    for i in range(2, k+1):
        moving[i] = rhs(L, R, i) - fixed[i]
        if left and i == 2:
            L[1] = L[2]
    vertices.append(tuple(moving))

returned = all(x == O for x in L+R)
assert returned
print("k=16 returned both endpoints to zero:", returned)

for level in (16, 15):
    V = [v[:level+1] for v in vertices]
    residuals = []
    for j in range(20):
        u, v = V[j], V[(j+1) % 20]
        l, r = (u, v) if j % 2 == 0 else (v, u)
        assert l[1] == l[2] and r[1] == O
        residuals.extend(l[i]+r[i]-rhs(l, r, i) for i in range(2, level+1))
    gaps = [V[j][0]-V[j-2][0] for j in range(20)]
    assert all(x == O for x in residuals)
    assert gaps == word and all(x != O for x in gaps)
    print("k =", level, "zero cyclic incidence residuals:", len(residuals),
          "nonzero cyclic two-step color differences:", len(gaps))

# A concrete specialization in a remaining odd characteristic.
def at_F7(x):
    num, den = x.as_expr().subs(t.as_expr(), 1).as_numer_denom()
    return int(num)*pow(int(den), -1, 7) % 7

print("F7, t=1, h:", tuple(map(at_F7, h)))
for level in (16, 15):
    distinct = len({(j % 2, tuple(map(at_F7, v[:level+1])))
                    for j, v in enumerate(vertices)})
    assert distinct == 20
    print("F7 distinct cycle vertices at k =", level, ":", distinct)
```
