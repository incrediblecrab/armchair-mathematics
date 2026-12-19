```python
from fractions import Fraction
from itertools import product
from math import factorial, prod
import numpy as np

# Lift the one-digit test to an exact rational using integer genus convolutions.
target = (5, 6, 6)
times = (7, 8, 9)
scale = [4**j * prod(range(1, 2*j, 2)) for j in times]
profiles = list(product(*(range(n + 1) for n in target)))
idx = {a: m for m, a in enumerate(profiles)}
splits = [[idx[b] for b in product(*(range(n + 1) for n in a))]
          for a in profiles]
weights = [6*a + 7*b + 8*c for a, b, c in profiles]
strides = (49, 7, 1)
size = len(profiles)
G = 2 + (max(weights) + 9)//3

def zero():
    return np.zeros(G, dtype=object)

def trim(z):
    n = len(z)
    while n > 1 and not z[n-1]:
        n -= 1
    return z[:n].copy()

def add_product(z, A, B, m, shift, factor):
    for r in splits[m]:
        s = m-r
        if A is B and r > s:
            continue
        p = np.convolve(A[r], B[s])
        f = factor * (2 if A is B and r != s else 1)
        z[shift:shift+len(p)] += p if f == 1 else f*p

U = [None]*size
B = [[None]*size for _ in range(19)]
H = [[None]*size for _ in range(10)]
for m, a in enumerate(profiles):
    w = weights[m]
    z = zero()
    z[0] = int(m == 0)
    for n, j, d in zip(a, times, strides):
        if n:
            p = H[j][m-d]
            z[:len(p)] += p
    U[m] = trim(z)
    B[2][m] = 2*U[m]

    for k in range(3, 19):
        v = k-1
        e = v % 2
        p = B[v][m]
        degrees = w + (v-3*e)//2 - 3*np.arange(len(p))
        assert degrees[-1] >= 0
        z = zero()
        z[e:e+len(p)] += p*degrees
        for i in range(2, k//2 + 1):
            j = k-i
            add_product(z, B[i], B[j], m, (i%2)*(j%2), 1 if i == j else 2)
        B[k][m] = trim(z)

    for j in range(1, 10):
        z = zero()
        p = B[2*j][m]
        z[:len(p)] += p
        for i in range(1, j):
            add_product(z, B[2*i], H[j-i], m, 0, 1)
        H[j][m] = 2*trim(z)

# Check all one-time linear coefficients against string and the one-point formula.
for i, j in enumerate(times):
    m = strides[i]
    for h in range(j//3 + 1):
        assert U[m][h]*factorial(j-3*h)*24**h*factorial(h) == scale[i]

def jet(d):
    ans = []
    for m, w in enumerate(weights):
        k = 1+w-d
        ans.append(factorial(d)*int(U[m][k//3])
                   if k >= 0 and k%3 == 0 and k//3 < len(U[m]) else 0)
    return ans

def mul(A, B):
    return [sum(A[r]*B[m-r] for r in sp) for m, sp in enumerate(splits)]

u, ux, uxx, u4 = map(jet, (0, 1, 2, 4))
terms = [48*mul(mul(u, u), u)[-1], 6*mul(ux, ux)[-1],
         24*mul(u, uxx)[-1], u4[-1]]
assert [z % 7**16 for z in terms] == [7**15] + [2*7**15]*3

D = 144*prod(s**n for s, n in zip(scale, target))
K = Fraction(sum(terms), D)
I = K * Fraction(prod(map(factorial, target)), 97*98)

def v7(n):
    assert n != 0
    v = 0
    while n % 7 == 0:
        n //= 7
        v += 1
    return v

def unit(q, v, modulus):
    q = q*Fraction(7)**(-v)
    return q.numerator*pow(q.denominator, -1, modulus) % modulus

v = v7(I.numerator) - v7(I.denominator)
print("I numerator =", I.numerator)
print("I denominator =", I.denominator)
print("v7 of four scaled terms =", [v7(z) for z in terms])
print("v7 of their sum =", v7(sum(terms)))
print("v7(K) =", v7(K.numerator)-v7(K.denominator))
print("v7(I) =", v, "; unit mod 7^6 =", unit(I, v, 7**6))
print("7^12 K mod 7 =", (7**12*K.numerator)*pow(K.denominator//7**v7(K.denominator), -1, 7)//1 % 7
      if K.denominator % 7 else (7**(12-v7(K.denominator))*K.numerator
      * pow(K.denominator//7**v7(K.denominator), -1, 7)) % 7)
```
