import json
from functools import lru_cache

import sympy as sp

q, k = sp.symbols("q k")


@lru_cache(None)
def gaussian(n, d):
    if not 0 <= d <= n:
        return 0
    if d == 0 or d == n:
        return 1
    return sp.expand(gaussian(n - 1, d - 1) + q**d * gaussian(n - 1, d))


def flag_count(mask):
    # Bit d selects matroid rank d+1, i.e. affine dimension d.
    dims = [d for d in range(4) if mask & (1 << d)]
    if not dims:
        return 1

    d = dims[0]
    # An affine d-space gives a flat unless it lies in an omitted slice.
    # A transverse space is spanned by its intersections with two kept slices.
    count = (q**(4 - d) * gaussian(4, d)
             - (q - k) * q**(3 - d) * gaussian(3, d))
    for e in dims[1:]:
        # Every superspace of a retained flat is retained. Its direction
        # modulo the current direction determines it uniquely.
        count *= gaussian(4 - d, e - d)
        d = e
    return count


# Subset Mobius inversion takes the flag f-vector to the flag h-vector.
beta = [flag_count(mask) for mask in range(16)]
for bit in (1, 2, 4, 8):
    for mask in range(16):
        if mask & bit:
            beta[mask] -= beta[mask ^ bit]

# Theorem 4.9: complements of stable subsets of {1,2,3}.
A = sp.expand(beta[15])
B = sp.expand(sum(beta[15 ^ bit] for bit in (1, 2, 4)))
C = sp.expand(beta[10])  # complement of {1,3} is {2,4}

# H*(x) = (1+x)^4 gamma(x/(1+x)^2). Each negative gamma root
# gives two negative real x-roots. Certify a common negative test
# value between the gamma roots throughout the family.
witness = sp.expand(2*q*B - 4*A - q**2*C)  # -4 gamma(-q/2)
assert sp.degree(witness, k) <= 1
assert witness.subs({q: 2, k: 2}) > 0
for endpoint in (2, q):
    poly = sp.Poly(witness.subs(k, endpoint), q)
    assert poly.eval(3) > 0 and poly.count_roots(3, sp.oo) == 0
# Affinity in k now gives positivity between the two endpoints.

Q = 2**31 - 1  # prime
K = (Q + 1) // 2
a, b, c = (int(v.subs({q: Q, k: K})) for v in (A, B, C))
discriminant = b*b - 4*a*c

print(json.dumps({
    "violates": discriminant < 0,
    "parameters": f"rank=5, q={Q}, k={K}",
    "value": f"B^2-4AC={discriminant}; (A,B,C)=({a},{b},{c})",
    "construction": (
        f"Column matroid over the prime field F_{Q}. Take each column "
        f"(1,s,u,v,w)^T once for s=0,...,{K-1} and u,v,w in F_{Q}."
    ),
}))
