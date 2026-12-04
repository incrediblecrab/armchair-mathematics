```python
import sympy as S

# Fourier indices (a,b) denote a*p+b*q, p=(n,0,0), q=(n,1,0).
n, L = S.symbols("n L", positive=True)
beta = S.sqrt(n*n + 1)
c2 = 4*n*n + 1
V = S.Matrix
zero = V([0, 0, 0])

def freq(j):
    a, b = j
    return V([n*(a+b), b, 0])

def B(u, v):
    out = {}
    for j, U in u.items():
        for k, W in v.items():
            s = (j[0]+k[0], j[1]+k[1])
            out[s] = out.get(s, zero) + S.I * U.dot(freq(k)) * W
    return {j: W.applyfunc(S.factor) for j, W in out.items() if W.applyfunc(S.expand) != zero}

def pairing(u, v):
    return S.expand(sum(U.dot(v.get((-a,-b), zero)) for (a,b), U in u.items()))

w = {}
for sign in [1, -1]:
    w[sign,0] = V([0, n, -sign*S.I*L])/2
    w[0,sign] = V([-1, n, -sign*S.I*L])/2
assert all(U.dot(freq(j)) == 0 for j,U in w.items())
ww = B(w,w)
assert set(ww) <= {(1,1),(-1,-1),(1,-1),(-1,1)}
assert all(U[2] == 0 for U in ww.values())

# z = -P_{>n+1} P B(w,w), the exact initial derivative of the discarded velocity.
z = {}
for j in [(1,1),(-1,-1)]:
    k, U = freq(j), ww[j]
    z[j] = (-U + k*(k.dot(U)/k.dot(k))).applyfunc(S.factor)
Lamw = {j: (n if j[0] else beta)*U for j,U in w.items()}
Fprime = -pairing(Lamw,B(w,z)) - pairing(Lamw,B(z,w))
predicted = n*n*(beta-n)*(L*L-c2-n*beta)/(8*c2)
assert S.simplify(Fprime-predicted) == 0
unweighted = -pairing(w,B(w,z)) - pairing(w,B(z,w))
assert S.simplify(unweighted + pairing(z,z)) == 0
print("z_(1,1) =", z[1,1].T)
print("F'(0) =", predicted)
print("unweighted derivative =", S.factor(unweighted))
print("n=1, L=3:", S.simplify(Fprime.subs({n:1,L:3})))
```
