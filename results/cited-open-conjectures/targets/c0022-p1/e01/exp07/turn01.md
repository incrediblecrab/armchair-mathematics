```python
import sympy as sp

d, i, q, s, Q, D, T = sp.symbols("d i q s Q D T", positive=True)
# For the unitary graph, Q=s^2, D=Q^d, T=Q^i.
def residual(k, theta, b, c, prev, cur, nxt):
    return sp.factor(c*prev + (k-b-c)*cur + b*nxt - theta*cur)

kH = d*(q-1)
thetaH = kH-q
def h(j):
    return 1-j/d-(j/d)/(q-1)  # unchanged vs. changed first coordinate

kU = s*(D-1)/(Q-1)
thetaU = s*(D/Q-1)/(Q-1)-1
def S(t):
    return Q*(1-1/t)/(Q-1)
def u(t):
    return 1-(1-thetaU/kU)*S(t)

rH = residual(kH, thetaH, (d-i)*(q-1), i, h(i-1), h(i), h(i+1))
rU = residual(kU, thetaU, s*(D-T)/(Q-1), (T-1)/(Q-1),
              u(T/Q), u(T), u(Q*T))
assert rH == rU == 0
assert sp.cancel((1-h(i))/(1-h(sp.S.One))-i) == 0
assert sp.cancel(S(Q*T)-S(T)-1/T) == 0
print("Symbolic recurrence residuals (Hamming, unitary):", rH, rU)
print("Normalized cosine-sum increments (Hamming, unitary):", 1, 1/T)

# Independently recover theta_1 and every score from each example's layer matrix.
def certificate(name, b, c, expected):
    n, k = len(b), b[0]
    B = sp.zeros(n)
    for j in range(n):
        B[j,j] = k-b[j]-c[j]
        if j: B[j,j-1] = c[j]
        if j+1 < n: B[j,j+1] = b[j]
    spectrum = sorted(B.eigenvals(), reverse=True)
    theta = spectrum[1]
    cosines = [sp.S.One, theta/k]
    for j in range(1, n-1):
        cosines.append(((theta-B[j,j])*cosines[j]-c[j]*cosines[j-1])/b[j])
    assert B*sp.Matrix(cosines) == theta*sp.Matrix(cosines)
    scores = [j*j*(1-cosines[1])/(1-cosines[j]) for j in range(1,n)]
    assert scores == expected and all(x < y for x,y in zip(scores,scores[1:]))
    print(name, "spectrum:", spectrum, "scores:", scores)

n = 5
certificate("H(5,3)", [2*(n-j) for j in range(n+1)], list(range(n+1)),
            list(range(1,n+1)))
br = [(4**j-1)//3 for j in range(n+1)]
certificate("Unitary, d=5, s=2", [2*(br[n]-x) for x in br], br,
            [sp.Rational(j*j*4**(j-1),br[j]) for j in range(1,n+1)])
```
