```python
from fractions import Fraction as F
from math import gcd

def full_degree(q, k):
    # Invert the subfield counts: exact[e] counts torus elements
    # whose degree over F_q is exactly e.
    n = q**k + 1
    exact = {}
    for e in range(1, 2*k + 1):
        if (2*k) % e == 0:
            exact[e] = gcd(n, q**e - 1) - sum(
                a for d, a in exact.items() if e % d == 0
            )
    assert sum(exact.values()) == n
    return exact[2*k]

def block_mass(m, q):
    return sum(F(full_degree(q, k), 2*k*(q**k + 1))
               for k in range(m//2 + 1, m))

target = F(89, 325)
for q in (2, 4):
    print("q =", q, "(k, full-degree count, norm-one torus order):",
          [(k, full_degree(q, k), q**k + 1) for k in (3, 4, 5, 6)])

# For k>=7 the number of non-full-degree elements is at most
# 1 + sum(q**(k//p) for odd primes p dividing k)
# < 2*q**(k//3). Since k-k//3 >= 5, their fraction is < 1/16.
large_k_floor = 1 - F(1, 16)
# For k=4,5,6 the bad fractions are 1/(q^4+1),
# 1/(q^4-q^3+q^2-q+1), 1/(q^4-q^2+1), largest at q=2.
uniform = min(large_k_floor, *(F(full_degree(2, k), 2**k + 1)
                                for k in (4, 5, 6)))
print("uniform full-degree fraction floor, k>=4:", uniform)

# For m=2t+1, the sum from t+1 through 2t of 1/(2k)
# increases by (1/(2t+1)-1/(2t+2))/2 when t increases by 1.
rank7_up = uniform * sum(F(1, 2*k) for k in (4, 5, 6))
# For k=3,4 the bad fractions decrease with q, so take q=4.
rank5_q4_up = block_mass(5, 4)

orders = {15: 1, 31: 6, 126: 2, 252: 1, 300: 1,
          77760: 1, 362880: 1, 23499295948800: 1}
rank5_q2 = 1 - sum(F(n*(c & -c)**2, c) for c, n in orders.items())
for scope, value in [("m=5 q=2, exact", rank5_q2),
                     ("m=5 even q>=4, lower bound", rank5_q4_up),
                     ("odd m>=7 even q, lower bound", rank7_up)]:
    assert value > target
    print(scope, ":", value, "excess over 89/325:", value - target)
```
