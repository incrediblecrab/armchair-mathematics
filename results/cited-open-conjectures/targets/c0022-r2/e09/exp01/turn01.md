```python
import sympy as sp

s = sp.symbols("s", positive=True)
x = sp.symbols("x")
q = s**2
k = q**2 + q + 1

# About a fixed 2-space U, put t = 2 - dim(U intersect Y).
# At distance 2t, inward extensions correspond to lines in (U+Y)/Y.
# At distance 2t+1, inward hyperplanes of Y contain U intersect Y.
# Duality gives the same counts about a 3-space.
c = [0, 1, 1, q + 1, q + 1, k]
b = [k - ci for ci in c]
L = sp.zeros(6)
for i in range(5):
    L[i, i+1], L[i+1, i] = b[i], c[i+1]

theta = s*(q + 1)
charpoly = L.charpoly(x).as_expr()
assert sp.expand(charpoly - (x*x-k*k)*(x*x-theta**2)*(x*x-q*q)) == 0
print("Layer eigenvalues: ±k, ±s(q+1), ±q")
print("k-theta =", sp.factor(k-theta), "; theta-q =", sp.factor(theta-q))

u = [sp.S.One, theta/k]
for i in range(1, 5):
    u.append(sp.factor((theta*u[i] - c[i]*u[i-1])/b[i]))
assert sp.cancel(theta*u[5] - c[5]*u[4]) == 0
S = [sp.factor((1-ui)/(1-u[1])) for ui in u]
T = {i: sp.factor(i*i/S[i]) for i in (3, 4, 5)}
K = 1 + 1/s + 1/(q*(q+1))
expected = [K, 1+K/s, (1+1/q)*K, 1+(1+1/q)*K/s]
assert all(sp.cancel(a-b) == 0 for a,b in zip(S[2:], expected))
print("S[2:6] =", S[2:])

H = sp.factor((S[4]-S[3])/S[3])
J = sp.factor((S[5]-S[4])/S[3])
print("H, J, H/J =", H, J, sp.factor(H/J))
print("limits of s^3 H, s^5 J, H/(qJ) =",
      [sp.limit(z, s, sp.oo) for z in (s**3*H, s**5*J, H/(q*J))])

assert sp.cancel(S[5]/S[3] - 1 - (1-1/S[3])/q) == 0
assert sp.cancel(S[5]-S[4] - 1/s**5) == 0
print("Exact ratios: S5/S3 = 1 + (1-1/S3)/q; S5/S4 = 1 + 1/(s^5 S4)")
print("q=4 exact scores T3,T4,T5:", [T[i].subs(s, 2) for i in (3, 4, 5)])
```
