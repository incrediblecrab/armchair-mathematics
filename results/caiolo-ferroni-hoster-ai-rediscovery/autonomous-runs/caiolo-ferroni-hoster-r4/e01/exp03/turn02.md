```python
from math import comb, prod

# Pair flags that agree below rank six in the inclusion-exclusion for beta.
W = [[0]*6 for _ in range(4)]
for S in range(32):
    if S & (S << 1):
        continue
    D = 31 ^ S
    for U in range(32):
        if U & ~D:
            continue
        ranks = [j for j in range(1,6) if U & (1 << (j-1))]
        W[S.bit_count()][max(ranks, default=0)] += (
            (-1)**(D.bit_count()-U.bit_count())
            * prod(comb(b,a) for a,b in zip(ranks,ranks[1:]))
        )

# For each linear functional L on cubics, write
# R_L(s) = sum_j v[j] C(s,j) / C(s,6), v[j] = L(sum_d W[d][j] t^d).
# Since sum_H C(|H|,6)=C(n,6), L(G)=sum_H C(|H|,6)(R_L(|H|)-R_L(n)).
# Thus strictly decreasing R_L certifies a sign for every admissible k.
tests = {
    "G(0)": (1,0,0,0),
    "-512 G(-1/8)": (-512,64,-8,1),
    "G(-1)": (1,-1,1,-1),
    "[t^3]G": (0,0,0,1)
}
for name, weights in tests.items():
    v = [sum(a*b for a,b in zip(weights,col)) for col in zip(*W)]
    # (s+1) C(s,6) (R_L(s)-R_L(s+1)) = sum_j (6-j) v[j] C(s+1,j).
    # Expand this in C(s-6,i) by Vandermonde.
    row = [sum((6-j)*v[j]*comb(7,j-i) for j in range(i,6)) for i in range(6)]
    print(name, "Newton coefficients:", row, "strictly positive for s>=6:",
          row[0] > 0 and min(row) >= 0)
    for s in (6,7,49,1000):
        N = lambda h: sum(v[j]*comb(h,j) for j in range(6))
        assert ((s+1)*(N(s)*comb(s+1,6)-N(s+1)*comb(s,6))
                == comb(s+1,6)*sum(a*comb(s-6,i) for i,a in enumerate(row)))
```
