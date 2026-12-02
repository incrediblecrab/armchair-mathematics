```python
from fractions import Fraction as F
from itertools import accumulate
from math import gcd, prod

def e(Q, j):
    return F((-1)**j, prod(Q**h - 1 for h in range(1, j + 1)))

# Index the three eigenvalues of F_4^* by exponents 0,1,2.
# For eigensubspaces of dimensions i,j,k, determinant filtering changes
# the GL weight only when they span the whole space. Then the weight
# is tripled if j+2k = 0 mod 3 and is zero otherwise.
N = 15
a = [e(4, j) for j in range(N + 1)]
coeff = [F(0) for _ in a]
corr = [F(0) for _ in a]
for i in range(N + 1):
    for j in range(N + 1 - i):
        for k in range(N + 1 - i - j):
            n = i + j + k
            w = a[i] * a[j] * a[k]
            coeff[n] += w
            corr[n] += (3 * int((j + 2*k) % 3 == 0) - 1) * w

base = list(accumulate(coeff))
delta = [b + c for b, c in zip(base, corr)]
for d in range(2, N + 1):
    assert corr[d] == (2 * e(64, d//3) if d % 3 == 0 else 0)
assert delta[3] == F(2, 7)
for d in (3, 9):
    A, B = delta[d].as_integer_ratio()
    order = 4**(d*(d-1)//2) * prod(4**h - 1 for h in range(2, d+1)) // gcd(d, 3)
    assert order % B == 0
    print("d,q =", d, 4, "degree =", (4**d-1)//3)
    print("base =", base[d], "correction =", corr[d], "full delta =", delta[d])
    print("derangements =", A*(order//B), "order =", order, "325A-89B =", 325*A-89*B)
print("q=4 minimum through d=15:", min(delta[2:]),
      "at d =", [d for d in range(2, N+1) if delta[d] == min(delta[2:])])

# Uniform lower bounds for d>=3. The base is an alternating sum of
# decreasing elementary symmetric sums, hence at least its degree-3 sum.
# Order-r correction weights total S=(q-1)/(r*(q**r-1)); the unsigned
# degree-k coefficient is <= S**k/k!. Negative r=2 terms have k>=3.
def base3(q):
    return F(q*(q+1), 3*(q*q+q+1))

def loss2(q):
    return F(1, 6*(2*(q+1))**3)

lower = {
    "q=2": base3(2),
    "q=3": base3(3) - loss2(3),
    "q=4": base3(4) - F(2, 3*(4**2+4+1)),
    "q=5": base3(5) - loss2(5) - F(2*(5-1), 4*(5**4-1)),
    # Sum phi(r)*S over all admissible r>=3 is at most
    # sum_{r>=3} q**(1-r) = 1/(q*(q-1)). Both losses decrease with q.
    "q>=7": base3(7) - loss2(7) - F(1, 7*6),
}
for label, value in lower.items():
    assert value >= F(2, 7) > F(89, 325)
    print(label, "uniform lower bound for d>=3:", value)
```
