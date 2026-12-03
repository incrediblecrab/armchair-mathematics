```python
from fractions import Fraction as F
from math import gcd

# L_j(a) is the fraction of F_{q^j}^* with norm a and degree > k.
# B_m(a) is GL_m mass with determinant a and all factor degrees > k.
# The rational-canonical-form product gives m B_m = sum_j L_j * B_{m-j}
# (convolution in F_q^*). Check the recurrence independently by counting
# exact-degree elements via subtraction over subfields.
def rough(q, k, N):
    t = q - 1
    B = [[F(int(a == 0)) for a in range(t)]]
    L = {}
    for j in range(1, N + 1):
        exact = {}
        for d in range(1, j + 1):
            if j % d:
                continue
            g = gcd(j // d, t)
            exact[d] = [
                (g * ((q**d - 1) // t) if a % g == 0 else 0)
                - sum(row[a] for h, row in exact.items() if d % h == 0)
                for a in range(t)
            ]
            assert min(exact[d]) >= 0
        L[j] = [F(sum(row[a] for d, row in exact.items() if d > k), q**j - 1)
                for a in range(t)]
        B.append([
            sum((L[h][b] * B[j-h][(a-b) % t]
                 for h in range(k+1, j+1) for b in range(t)), F()) / j
            for a in range(t)
        ])
    return L, B

# Induction certificate. If (q-1)L_j(a) >= lead for j>k, and
# sum_{j>k}(1-sum_a L_j(a)) <= loss, then (q-1)B_m(a) >= C
# for all m>k, with C = lead/(2k+1+loss).
# For n>=2k, small-factor dimension s=0,...,k-1 gives k disjoint
# events, each of conditional mass >= C, all avoiding dimension k.
def certificate(k, lead, loss):
    C = lead / (2*k + 1 + loss)
    assert lead - C*(2*k + 1 + loss) == 0
    return C

cut, seed = F(89, 325), F(2, 7)

# q>=4, j>k>=2: the discarded elements lie in proper subfields.
# (q-1)*sum_{h<=floor(j/2)}(q^h-1)/(q^j-1)
# <= q^(1-ceil(j/2)) <= 4^(1-ceil(j/2)).
# Conditional loss is at most this; total loss is at most this/(q-1).
loss4 = 2 * F(1, 4) / (1 - F(1, 4)) / 3
C4 = certificate(2, F(3, 4), loss4)
print("q>=4, k>=2: total loss bound; minimum k*C (at k=2); gap over seed:",
      loss4, 2*C4, 2*C4-seed)
assert 2*C4 > seed

# q=2, k=2: loss at j>=3 is (2^gcd(2,j)-1)/(2^j-1).
# Its maximum is 1/5. Bound the tail j>=4 by (24/7)*2^(-j).
loss2 = F(1, 7) + F(24, 7)*F(1, 8)
C2 = certificate(2, F(4, 5), loss2)
print("q=2, k=2: total loss bound; 2*C; gap over seed:", loss2, 2*C2, 2*C2-seed)
assert 2*C2 > seed

# q=4, k=1: handle m=2,3 directly, then use the same induction
# with C=2/7. For j>=4 the worst conditional loss is <=9/(4^4-1).
loss1 = 3 * F(16, 15) * (F(1, 16) / (1-F(1, 4)))
lead1 = 1-F(9, 4**4-1)
slack = lead1 - seed*(3+loss1)
print("q=4, k=1: total loss bound; induction slack for m>=4:", loss1, slack)
assert slack > 0

for q, k in [(2, 2), (4, 1), (4, 2), (4, 3), (4, 7), (8, 2)]:
    N = 42
    L, B = rough(q, k, N)
    t = q-1
    if k == 1:
        print("q=4 m=2,3: no-linear-factor proportions by determinant:",
              [[str(t*x) for x in B[m]] for m in (2, 3)])
        assert min(t*x for m in (2, 3) for x in B[m]) == seed
        assert min(t*x for m in range(4, N+1) for x in B[m]) > seed
    else:
        lead, loss = (F(4, 5), loss2) if q == 2 else (F(3, 4), loss4)
        C = certificate(k, lead, loss)
        assert min(t*x for j in range(k+1, N+1) for x in L[j]) >= lead
        assert sum(1-sum(L[j]) for j in range(k+1, N+1)) <= loss
        assert min(t*x for m in range(k+1, N+1) for x in B[m]) >= C
        if (q, k) == (4, 2):
            # For planes the small-factor-dimension criterion is exact.
            assert t*B[6][0] + sum(B[5]) == F(2433278, 5864859)

# In dimension 3 a plane derangement has irreducible characteristic
# polynomial. Remove the gcd(3,q-1) base-field elements of norm one.
def plane3(q):
    T = q*q + q + 1
    return F(T-gcd(3, q-1), 3*T)

print("n=3 planes: q=2,4 and lower bound for q>=8:",
      plane3(2), plane3(4), F(1, 3)*(1-F(3, 73)))
assert plane3(2) == plane3(4) == seed < F(1, 3)*(1-F(3, 73))
print("whole proposed search: minimum and gap over cutoff:", seed, seed-cut)
```
