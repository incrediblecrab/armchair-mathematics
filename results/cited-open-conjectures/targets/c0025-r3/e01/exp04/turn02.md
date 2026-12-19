```python
from fractions import Fraction as F
from math import prod

# Bound the untested tail of the same family. Separate all linear and
# quadratic factors, and use a union bound only on the remaining factors.
R, D, scale = 26, 20, 10**8
M = R + D
target = F(89, 325)

def exp_series(L):
    w = [F(1)]
    for i in range(1, len(L)):
        w.append(sum(L[s] * w[i-s] for s in range(1, i+1)) / i)
    return w

def small_weights(j, count):
    return exp_series([F(0)] + [F(count, 4**(j*s)-1)
                                for s in range(1, R//j+1)])

linear, quadratic = small_weights(1, 3), small_weights(2, 6)

# Removing the degree-1 and degree-2 Euler factors from the full
# GL series gives B_triv(z)/(1-z) and B_twist(z), respectively.
def inverse_small(twisted):
    L = [F(0)] * D
    for j, count in ((1, 3), (2, 6)):
        for s in range(1, (D-1)//j+1):
            if not twisted or s % 3 == 0:
                L[j*s] -= F(j*count, 4**(j*s)-1)
    return exp_series(L)

b, twist = inverse_small(False), inverse_small(True)
f = [sum(b[:i+1]) for i in range(D)]
h = [max(u+2*v, u-v) for u, v in zip(f, twist)]
assert f[:3] == [1, 0, 0] and h[:3] == [3, 0, 0]

# For either inverse product B, sum |[z^i]B| 2^i <= exp(18/5) < 81.
# Thus f_i <= B_triv(1)+81/2^(i+1), |twist_i| <= 81/2^i.
P_upper = prod((1-F(1, 4**i))**3 * (1-F(1, 16**i))**6
               for i in range(1, 5))
bulk = F(22, 100)
assert P_upper + F(405, 2**(D+1)) < bulk

# For S the positive small-factor product, log S(2) <=
# 3*(2/3)/(1-1/2) + 6*(4/15)/(1-1/4) < 7. Hence S(2) < 3^7.
# A small part of degree d supplies at most d+1 attainable dimensions.
tail = F(3 * 3**7 * (R+2), 2**(R+1))

def up(x):
    return -((-x.numerator * scale) // x.denominator)

f = list(map(up, f)) + [up(bulk)]*(M-D+1)
h = list(map(up, h)) + [up(bulk)]*(M-D+1)
terms = []
for a, wa in enumerate(linear):
    for c, wc in enumerate(quadratic):
        d = a + 2*c
        if d <= R:
            S = range(0, d+1, 1 if a else 2)
            terms.append((d, S, up(wa*wc)))

def upper(k, m):
    # For every attainable small dimension s, split the large factors
    # into degrees k-s and m-d+s. Primary weights satisfy w_(u+v)
    # <= w_u*w_v, so summing over splits bounds the original mass.
    # h bounds three times the large-part GL mass at any prescribed det.
    z = 0
    for d, S, w in terms:
        z += w * sum(f[k-s] * h[m-d+s] for s in S
                     if s <= k and d-s <= m)
    return F(z, scale**3) + tail

# Capping each of k,m at M loses nothing in this upper bound: even
# after subtracting R, capped arguments use the uniform bulk bound.
tested = [(upper(k, m), k, m) for k in range(2, M+1)
          for m in range(k, M+1) if k+m > 36
          and (m == M or (k+m) % 3 == 0)]
bad = [(k, m, float(u)) for u, k, m in tested if 1-u <= target]
u, k, m = max(tested)
print("capped pairs, worst (k,m), upper bound on fixed-point probability:",
      len(tested), (k,m), u, float(u))
print("uniform tail lower bound on delta:", 1-u, float(1-u))
print("unresolved capped pairs:", bad[:30], "total:", len(bad))
```
