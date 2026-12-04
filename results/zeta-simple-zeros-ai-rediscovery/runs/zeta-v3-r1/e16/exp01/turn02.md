```python
from mpmath import iv

iv.dps = 32
R, C = iv.mpf, iv.mpc
I = C(0, 1)
N = 32
logs = [iv.log(R(n)) for n in range(1, N + 1)]
coef = [1/R(12), -1/R(720), 1/R(30240), -1/R(1209600)]
h = 1/R(64)

def square_error(e):
    t = R([-e.b, e.b])
    return C(t, t)

def F(w):
    s = R(1)/2 + I*w
    terms = [iv.exp(-s*l) for l in logs]
    b = N/(s-1) + R(1)/2
    v = s/N
    for k in range(4):
        b += coef[k]*v
        v *= ((s + 2*k+1)/N)*((s + 2*k+2)/N)
    # Euler--Maclaurin remainder after B8:
    # sup |B8({x})|/8! < 4/6^8, |(s)_8| <= 24^8, Re s >= 1/4.
    rem = 4*R(4)**8/(7*R(N)**7)
    return sum(terms[:-1]) + terms[-1]*b + square_error(rem)

verts = ([(x, -16) for x in range(832, 1408)] +
         [(1408, y) for y in range(-16, 16)] +
         [(x, 16) for x in range(1408, 832, -1)] +
         [(832, y) for y in range(16, -16, -1)])
W = [C(x, y)/64 for x,y in verts]
W.append(W[0])
f = [F(w) for w in W[:-1]]
f.append(f[0])

# On the radius-1 disk about any boundary point, -3/4 <= Re s <= 7/4,
# 12 <= Im s <= 23. Use Euler--Maclaurin there with N=16 instead.
# |(s)_j| <= 25^j for j <= 8. The sum through n=15 is <= 15*8.
# 16^(1-Re s) <= 128. All four correction terms together are bounded
# by (32/6)*sum_{k>=1}(25/96)^(2k-1).
t = R(25)/96
M = 120 + R(128)/12 + 4 + R(32)/6*t/(1-t*t) + 4*128*t**8/(R(25)/4)
assert M < 150
# Cauchy: |F''| < 300. Linear interpolation on a segment of length h
# thus has uniform complex-norm error <= 300*h^2/8 (Peano kernel).
cap = 300*h*h/8
q = []
for a,b in zip(f, f[1:]):
    radius = abs(b-a) + cap
    assert abs(a) - radius > 1/R(20)
    assert 4*radius < abs(a)
    q.append(radius/abs(a))
print("Entire boundary: |F| > 1/20; every relative displacement < 1/4.")

# For each panel L(w)=log(F(w)/F(left)) is single-valued, L(left)=0,
# |L| <= q/(1-q). Integration by parts gives
# integral g dL = g(right)*L(right) - integral L dg.
sums = [C(0) for _ in range(3)]
err = [R(0) for _ in range(3)]
for j,qq in enumerate(q):
    ratio = f[j+1]/f[j]
    assert ratio.real > 0
    inc = C(iv.log(abs(ratio)), iv.atan2(ratio.imag, ratio.real))
    v = W[j+1] - R(35)/2
    sums[0] += inc
    sums[1] += v*inc
    sums[2] += v*v*inc
    e = h*qq/(1-qq)
    err[1] += e
    err[2] += 2*(abs(v)+h)*e

p = [(z+square_error(e))/(2*I*iv.pi) for z,e in zip(sums,err)]
for j,z in enumerate(p):
    print("p", j, z)
D = 2*p[2]-p[1]*p[1]
print("discriminant", D)
assert p[0].real > R(3)/2 and p[0].real < R(5)/2
assert D.real > 0
```
