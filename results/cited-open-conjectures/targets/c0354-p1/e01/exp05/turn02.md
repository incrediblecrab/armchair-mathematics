```python
# Bound every switch width at once, then use products to cover unbounded t.
def S(m, k):
    term = total = 1
    for j in range(1, k + 1):
        term = term * (m - j + 1) // j
        total += term
    return total

def balanced_product(t):
    a = t + 2 * ((3*t - 1) // 2)
    b = 8*t - 2 - a
    return 2 * S(a, (a-t)//2) * S(b, (b-t)//2)

# If z >= 0, require >=3t ones on X+C and >=2t zeros on Y.
# If z <= 0, require >=2t ones on X and >=3t zeros on Y+C.
# Ignoring agreement at v in either branch gives N <= 2*S(5t,2t)*S(3t,t).
worst_num, worst_den, worst_t = 0, 1, None
for t in range(201, 512):
    U = 2 * S(5*t, 2*t) * S(3*t, t)
    P = balanced_product(t)
    assert U < P, t
    if U * worst_den > worst_num * P:
        worst_num, worst_den, worst_t = U, P, t
print("201..511: all U<P; worst t and ceiling(10^6 U/P):",
      worst_t, (10**6 * worst_num + worst_den - 1) // worst_den)

# S(m,k) <= (1+x)^m / x^k for 0<x<=1. Taking x=2/3 and 1/2
# gives S(5t,2t)*S(3t,t) <= (3125/16)^t.
# If B(t) is the best product count on 8t-1 points, then
# B(t+u) >= 2*B(t)*B(u) by grouping the factors and adding one free point.
# Thus it suffices to beat 2*(3125/16)^t throughout one doubling interval.
least_num, least_den, least_t = None, 1, None
for t in range(512, 1024):
    num = balanced_product(t) << (4*t)
    den = 2 * 3125**t
    assert num > den, t
    if least_num is None or num * least_den < least_num * den:
        least_num, least_den, least_t = num, den, t
print("512..1023: all P>2*(3125/16)^t; worst t and floor(10^6 P/[2*(3125/16)^t]):",
      least_t, 10**6 * least_num // least_den)
```
