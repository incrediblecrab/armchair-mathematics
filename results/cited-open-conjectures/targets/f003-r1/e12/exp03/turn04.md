```python
from collections import Counter
from itertools import product
from math import gcd, isqrt
from sympy import factorint, primerange

# Catalogue-independent sieve, restricted to the proposed primitive actions.
# H=G_c=C_G(s) by maximality. For any prime ell | |s|, take h in <s>
# of order ell. Again C_G(h)=H: it contains H and G is centerless.
#
# If the base row is bijective, s^G acts sharply transitively on G/H.
# For g^{-1}hg in H, write g=y*b with y in s^G and b in H. Then h
# fixes y*c as well as c, so h*y*h^{-1}=y by uniqueness in the row.
# Thus g^{-1}hg=b^{-1}hb=h. It follows that h fixes only c, ell | n-1,
# and h is weakly closed in a Sylow ell-subgroup of G contained in H.
# The Z_ell^* theorem gives [h,G] <= O_{ell'}(G); hence ell cannot
# divide |T| for an almost-simple socle T.
#
# Use the standard Aut(T) description: a prime-order automorphism
# coprime to |T| must be of field type (up to Aut(T)-conjugacy).
# Alternating/sporadic socles have no such outer prime. Diagonal primes
# divide |T|; the only odd diagram prime is 3 in type D4, dividing |T|.
# In the field case Schur-Zassenhaus removes the inner-diagonal factor.
#
# Write q=r^(e*ell), r the defining prime. If |T|_r=q^N, the
# subfield centralizer has r-part (r^e)^N (diagonal factors are r').
# Since T is transitive, n=[T:C_T(h)], so r^(e*N*(ell-1)) divides n.
# We enumerate ALL positive e,N consistent with this necessary condition;
# there is no cutoff on Lie rank or field size assumed here.
degrees = list(range(65, 514, 4))
assert degrees[-1] == 513
prime_pairs = [(n, int(ell)) for n in degrees for ell in factorint(n-1) if ell != 2]
survivors = []
for n, ell in prime_pairs:
    for r in primerange(2, isqrt(n)+1):  # ell>=3, hence r^2 divides n
        r = int(r)
        if r == ell:
            continue
        v, m = 0, n
        while m % r == 0:
            v += 1
            m //= r
        for e in range(1, v//(ell-1)+1):
            for N in range(1, v//(e*(ell-1))+1):
                assert n % r**(e*N*(ell-1)) == 0
                survivors.append((n, ell, r, e, N))
print("degrees", len(degrees), "odd prime/degree pairs", len(prime_pairs))
print("all characteristic-part survivors (n,ell,r,e,N)", survivors)

# N=1 occurs only for type A1. Count its projective subfield
# centralizer directly, including the determinant condition for PSL.
# A projective matrix fixed by Frobenius has its unique first-nonzero-
# entry-1 representative over the fixed field. The extension has odd
# degree ell, so a subfield determinant is square upstairs iff square
# downstairs. All arithmetic survivors have prime fixed field.
def psl2_size(q):
    return q*(q*q-1)//gcd(2,q-1)

counts = Counter()
for n, ell, r, e, N in survivors:
    assert N == e == 1
    q = r**ell
    squares = {i*i % r for i in range(1, r)}
    fixed = 0
    for M in product(range(r), repeat=4):
        if next((x for x in M if x), 0) != 1:
            continue
        a,b,c,d = M
        fixed += (a*d-b*c) % r in squares
    assert fixed == psl2_size(r)
    order = psl2_size(q)
    index, rem = divmod(order, fixed)
    assert rem == 0
    prime_ok = order % ell != 0
    counts["coprime"] += prime_ok
    counts["coprime and exact index"] += prime_ok and index == n
    print("n", n, "PSL(2,%d)" % q, "field prime", ell,
          "socle order", order, "centralizer", fixed, "index", index,
          "coprime", prime_ok, "index matches", index == n)
print("remaining counts", dict(counts))
```
