```python
from math import comb, factorial
from fractions import Fraction

G, K, p = 55, 11, 11
Q = [[] for _ in range(K + 1)]
U = [[] for _ in range(K + 1)]

# Q[k][g] = 12^g (2g+k)! (t+k)^2 A_{g,k+1}(1^k,t).
# U[k][g] is the same integer polynomial evaluated at t=1.
for k in range(K + 1):
    for g in range(G + 1):
        w = 2*g + k
        if w == 0:
            f = [1]
        else:
            # First KdV, with one common factor (t+k) left outside r.
            r = [0] * (3*g + k)
            if g:
                for i, c in enumerate(Q[k][g-1]):
                    v = (w-1)*c
                    r[i] += k*k*v
                    r[i+1] += 2*k*v
                    r[i+2] += v
            # The side not containing t has j units and genus h.
            # Its choice accounts for comb(k,j); the two orders cancel 1/2.
            for j in range(1, k+1):
                choices = comb(k, j)
                for h in range(g+1):
                    v = choices * comb(w-1, 2*h+j-1) * U[j-1][h]
                    for i, c in enumerate(Q[k-j][g-h]):
                        r[i] += v*c
            f = [k*r[0]] + [r[i-1] + k*r[i] for i in range(1, len(r))] + [r[-1]]
        Q[k].append(f)
        U[k].append(sum(f))
        if g == 0:
            assert f == [factorial(k)*comb(k,i)*k**(k-i) for i in range(k+1)]
        if k:
            assert f[0] == w*k*U[k-1][g]  # string equation at t=0

def divide_linear(f, k):
    q = [0]*(len(f)-1)
    q[-1] = f[-1]
    for i in range(len(q)-2, -1, -1):
        q[i] = f[i+1] - k*q[i+1]
    assert f[0] == k*q[0]
    return q

num = divide_linear(divide_linear(Q[K][G], K), K)
den = 12**G * factorial(2*G+K)
A = [Fraction(c, den) for c in num]
assert len(A) == 175 and A[-1] == Fraction(1, 24**G * factorial(G))

def vp(n):
    assert n
    e = 0
    while n % p == 0:
        n //= p
        e += 1
    return e

def residue(x):
    assert x.denominator % p
    return x.numerator * pow(x.denominator, -1, p) % p

print("degree:", len(A)-1)
print("a b valuation_of_aggregate residue_of_11^12_times_aggregate")
for a in range(5, 16):
    b = 174 - 11*a
    c = A[b]
    print(a, b, vp(c.numerator)-vp(c.denominator), residue(p**12*c))
```
