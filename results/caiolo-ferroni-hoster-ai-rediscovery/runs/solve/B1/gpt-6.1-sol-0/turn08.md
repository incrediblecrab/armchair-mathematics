```python
from math import comb
from functools import lru_cache
import sympy as sp

x, u = sp.symbols("x u")
q = 17
N = q**4
B = q**16

@lru_cache(None)
def gaussian(d, k):
    if k < 0 or k > d:
        return 0
    numerator = denominator = 1
    for j in range(k):
        numerator *= q**(d-j) - 1
        denominator *= q**(k-j) - 1
    return numerator // denominator

# First computation: flag numbers and Theorem 4.9.
@lru_cache(None)
def alpha(d, n, mask):
    if not mask:
        return 1
    s = mask.bit_length()
    return sum(
        gaussian(d, i) * comb(n, s-i)
        * alpha(i, s-i, mask ^ (1 << (s-1)))
        for i in range(max(0, s-n), min(d, s)+1)
    )

flags = [
    alpha(8, N, S)
    + (B * (alpha(4, 1, S ^ 8) - alpha(4, 1, S)) if S & 8 else 0)
    for S in range(16)
]
beta = flags[:]
for j in range(4):
    for S in range(16):
        if S >> j & 1:
            beta[S] -= beta[S ^ (1 << j)]
assert min(beta) >= 0

g = [beta[15], beta[14] + beta[13] + beta[11], beta[10]]
H_flag = sp.Poly(
    g[0]*(1+x)**4 + g[1]*x*(1+x)**2 + g[2]*x**2, x
)

# Independent computation: incidence-kernel recursion on lower intervals,
# followed by the Mobius-weighted chain formula, without flag h-numbers.
@lru_cache(None)
def lower_H(d, n):
    if d+n == 0:
        return sp.Integer(1)
    answer = 0
    for i in range(d+1):
        for j in range(n+1):
            if i+j == 0:
                continue
            kernel = sp.prod(q**h*x-1 for h in range(i)) * (x-1)**j
            reduced = sp.div(sp.Poly(kernel, x), sp.Poly(x-1, x))
            assert reduced[1].is_zero
            answer += (
                gaussian(d, i) * comb(n, j)
                * reduced[0].as_expr() * lower_H(d-i, n-j)
            )
    return sp.expand(answer)

def ambient_mu_to_top(d, n):
    remaining = 4-d-n
    return -sum(
        gaussian(8-d, i) * comb(N-n, j)
        * (-1)**(i+j) * q**comb(i, 2)
        for i in range(remaining+1)
        for j in range(remaining-i+1)
    )

def aggregate_mu_abs(d, n):
    k = d+n
    old = gaussian(8, d) * comb(N, n) * ambient_mu_to_top(d, n)
    correction = 0
    if n <= 1:
        mu_inside_old_block = (-1)**(5-k) * q**comb(4-d, 2)
        correction = B * gaussian(4, d) * mu_inside_old_block
    return (-1)**(5-k) * (old-correction)

H_chain = sp.Integer(aggregate_mu_abs(0, 0))
for k in range(4):
    for d in range(k+1):
        n = k-d
        H_chain += (
            aggregate_mu_abs(d, n) * lower_H(d, n)
            * sum(x**j for j in range(1, 5-k))
        )
H_chain = sp.Poly(sp.expand(H_chain), x)
assert H_chain == H_flag

discriminant = g[1]**2 - 4*g[0]*g[2]
assert discriminant < 0
assert all(c > 0 for c in H_flag.all_coeffs())

print("PARAMETERS: q =", q, "N =", N, "blocks =", B)
print("Ground-set size =", (q**8-1)//(q-1) + N)
print("Flag f-numbers, indexed by rank-set bitmask 0,...,15:")
print(flags)
print("Gamma coefficients =", g)
print("Dual Chow coefficients, constant term first:")
print(list(reversed(H_flag.all_coeffs())))
print("Exact gamma discriminant =", discriminant)
print("Independent kernel/chain computation agrees:", H_chain == H_flag)
print("Exact number of real zeros of H* =", H_flag.count_roots(-sp.oo, sp.oo))

for c in range(1, 17):
    f = sp.Poly(u**4+u+c, u, modulus=q)
    if f.is_irreducible:
        print("Explicit field: F_17[u]/(", f.as_expr(), ")")
        break
```

