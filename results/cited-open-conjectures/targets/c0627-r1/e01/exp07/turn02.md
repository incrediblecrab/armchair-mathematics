```python
from itertools import combinations_with_replacement
from collections import Counter
from math import comb, factorial

# Write q=3Q, y_i=u_i+Q*j_i, 0<=u_i<Q. Varying j_i does not
# affect the next coordinate's carry, since 3 divides Q.
# Find every local parameter triple for which the high digit of x_i
# is zero for ALL previous residues s and ALL current low parts u_i
# when j_i=0. Such triples cannot supply a parity-changing lift.
for q in (9, 27, 81, 243):
    Q = q // 3
    rigid = []
    for a in range(1, q, 3):
        for c in range(3):
            for w in range(q):  # w is the coordinate of the chosen mark
                if all((a*u-Q*c*s-w) % q < Q
                       for s in range(3) for u in range(Q)):
                    rigid.append((a,c,w))
    print("q =", q, "local triples tested =", q*q,
          "rigid triples (a_i,c_{i-1},w_i) =", rigid)

# Exact indexed count using ONE specified mark in the unperturbed base.
# Coordinate permutations and independent sign changes preserve this count.
# Weight the orbit representatives to account for every possible mark vector.
for q, r in ((9,5), (9,7), (27,5)):
    B = 2*r*(q-1)+1
    digit = (1 << B)-1
    degree = r*q-1
    mask = (1 << (B*(degree+1)))-1
    C = [comb(q-1,i) for i in range(q)]
    P = []
    for w in range(q//2+1):
        p = 0
        for y in range(q):
            x = (y-w) % q
            p += (C[x]*C[y]) << (B*(x+y))
        P.append(p)

    lo = hi = None
    tested = zero = reps = nlo = 0
    for v in combinations_with_replacement(range(len(P)),r):
        p = 1
        for w in v:
            p = (p*P[w]) & mask
        n = (p >> (B*degree)) & digit
        freq = Counter(v)
        orbit = factorial(r)
        for f in freq.values():
            orbit //= factorial(f)
        orbit *= 2**(r-freq[0])
        reps += 1
        tested += orbit
        zero += orbit*(n==0)
        if lo is None or n < lo[0]:
            lo = (n,v)
            nlo = 0
        if n == lo[0]:
            nlo += orbit
        if hi is None or n > hi[0]:
            hi = (n,v)
    assert tested == q**r
    print("q,r =", (q,r), "representatives =", reps, "mark vectors =", tested,
          "zero counts =", zero, "minimum and representative =", lo,
          "vectors attaining minimum =", nlo, "maximum and representative =", hi)
```
