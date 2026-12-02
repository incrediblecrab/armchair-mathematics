import json
from functools import lru_cache
from sympy import Poly, expand, symbols

q, k = symbols("q k")  # k+1 retained directions, 1 <= k <= q


@lru_cache(None)
def gaussian(n, j):
    if not 0 <= j <= n:
        return 0
    if j == 0 or j == n:
        return 1
    return expand(gaussian(n - 1, j - 1) + q**j * gaussian(n - 1, j))


@lru_cache(None)
def flags(d, j, ranks):
    """Count flags of the specified ranks strictly inside a (d,j)-flat."""
    if not ranks:
        return 1
    b = ranks[-1]
    total = 0

    # j is the dimension of the image under projection to the last two
    # coordinates. A subspace is spanned by retained points iff its image
    # is zero, a retained direction, or the full plane (two directions
    # suffice). Such subspaces therefore represent flats without duplicates.
    for i in range(max(0, b - (d - j)), min(j, b) + 1):
        images = k + 1 if (j, i) == (2, 1) else gaussian(j, i)
        kernels = gaussian(d - j, b - i)
        # With image and kernel fixed, lifts are graphs of linear maps
        # from the i-dimensional image into the quotient of the kernel space.
        lifts = q ** (i * (d - j - (b - i)))
        total += images * kernels * lifts * flags(b, i, ranks[:-1])
    return expand(total)


alpha = {}
for mask in range(16):
    ranks = tuple(r for r in range(1, 5) if mask & (1 << (r - 1)))
    alpha[mask] = flags(5, 2, ranks)


def beta(mask):
    return expand(sum(
        (-1) ** bin(mask ^ sub).count("1") * alpha[sub]
        for sub in range(16) if (sub & mask) == sub
    ))


# Theorem 4.9: omit a stable subset of {1,2,3} from {1,2,3,4}.
A = beta(15)
B = expand(sum(beta(15 ^ bit) for bit in (1, 2, 4)))
C = beta(15 ^ (1 | 4))
D = Poly(B**2 - 4*A*C, q, k)

# An exact family-wide certificate: q and k are positive, and the
# nonzero discriminant has no negative monomial coefficient in q,k.
assert not D.is_zero and all(c > 0 for c in D.coeffs())

Q = 65537
m = (Q + 1) // 2
params = {q: Q, k: m - 1}
a, b, c = (int(f.subs(params)) for f in (A, B, C))
delta = b*b - 4*a*c

print(json.dumps({
    "violates": delta < 0,
    "parameters": f"rank=5, q={Q}, retained pencil hyperplanes={m} of {Q+1}",
    "value": f"A={a}; B={b}; C={c}; B^2-4AC={delta}",
    "construction": (
        f"Over the prime field F_{Q}, take one point per 1-dimensional "
        f"subspace of F_{Q}^5 satisfying v5=s*v4 for at least one integer "
        f"s in [0,{m-1}]. Include the common kernel v4=v5=0. "
        "Independence is linear independence of representative vectors."
    )
}))
