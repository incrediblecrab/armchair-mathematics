```python
from fractions import Fraction
from itertools import combinations
from math import comb, factorial

# In the link of the all-midpoint simplex, a maximal cone omits j and
# has equally many positive and negative rays. Evaluate the top power of
# the sum of all ray divisors by localization at the generic vector (0,1,...,n-1).
def link_top(n):
    k = (n-1)//2
    total = Fraction()
    for j in range(n):
        others = [i for i in range(n) if i != j]
        den = (-1)**(k+j) * factorial(j) * factorial(n-1-j)
        total += Fraction(sum((2*sum(A)-sum(others))**(n-1)
                              for A in combinations(others,k)), den)
    return total

# Independent normalized volume of the proposed link polytope:
# the (n-1)st finite difference of its lattice count in [-r,r]^n, sum x_i=0.
def slice_volume(n):
    def count(r):
        return sum((-1)**j * comb(n,j) *
                   comb(n*r-j*(2*r+1)+n-1,n-1)
                   for j in range(n*r//(2*r+1)+1))
    return sum((-1)**(n-1-r)*comb(n-1,r)*count(r) for r in range(n))

# Midpoint boxes modulo S_n: multisets of n residues in [0,q-1].
def box_orbits(n,q):
    N = n*(q-1)
    dp = [[0]*(N+1) for _ in range(n+1)]
    dp[0][0] = 1
    for residue in range(q):
        for size in range(1,n+1):
            for s in range(residue,size*residue+1):
                dp[size][s] += dp[size-1][s-residue]
    return dp[n][::q]

observed = {(3,2):[1,2,5,2], (5,2):[1,2,5,11,14,7,2],
            (5,3):[1,3,11,28,46,28,8,1], (5,4):[1,5,19,59,112,76,21,4]}
for n in range(3,18,2):
    top = link_top(n)
    assert top == slice_volume(n) and top > 0
    print("n =", n, "invariant divisor top self-intersection =", top)
    for q in range(2,n):
        b = box_orbits(n,q)
        A = n-(n+q-1)//q
        assert len(b) == A+1 and min(b) > 0
        # Each box orbit contributes an invariant in its age plus every
        # link degree 0,...,n-1 if the star restriction is applied.
        bound = [sum(b[max(0,m-n+1):min(A,m)+1]) for m in range(A+n)]
        assert all(bound) and len(bound)-1 == 2*n-1-(n+q-1)//q
        if (n,q) in observed:
            assert all(x <= y for x,y in zip(bound,observed[n,q],strict=True))
            print("  q =", q, "box orbit counts =", b,
                  "degreewise lower bound =", bound)
```
