```python
from math import comb, prod

# W[d][j] collects the Theorem 4.9 terms whose ranks below six
# have maximum j (j=0 for the empty set). Pair flags with/without rank six.
W = [[0]*6 for _ in range(4)]
for S in range(32):
    if S & (S << 1):
        continue
    D = 31 ^ S
    U = D
    while True:
        ranks = [i+1 for i in range(5) if U >> i & 1]
        j = max(ranks, default=0)
        chains = prod(comb(b, a) for a, b in zip(ranks, ranks[1:]))
        W[S.bit_count()][j] += (-1)**(D.bit_count()-U.bit_count()) * chains
        if not U:
            break
        U = (U-1) & D

def gamma(p, m, k):
    n = m*p
    h = comb(n, 6) - k*comb(m, 6)
    moments = [h*comb(6,j) + k*comb(m,j) - comb(n,j) for j in range(6)]
    g = tuple(sum(a*b for a,b in zip(row, moments)) for row in W)
    assert g[0] == comb(n-1,6) - k*comb(m-1,6)
    return g

def disc(g):
    d,c,b,a = g
    return b*b*c*c - 4*a*c**3 - 4*b**3*d - 27*a*a*d*d + 18*a*b*c*d

def pencil(p,m):
    K = p**6
    A, B = gamma(p,m,0), gamma(p,m,K)
    # Q(z) = disc_t(A(t) + z B(t)).
    # For 0<k<K, z=k/(K-k) and A+zB=(1+z)G_k.
    def at(z):
        return disc(tuple(a+z*b for a,b in zip(A,B)))
    q0, q4 = disc(A), disc(B)
    plus, minus = at(1), at(-1)
    odd = (plus-minus)//2
    q2 = (plus+minus)//2 - q0 - q4
    q3 = ((at(2)-q0-4*q2-16*q4)//2-odd)//3
    q = (q0, odd-q3, q2, q3, q4)
    assert sum(c*3**i for i,c in enumerate(q)) == at(3)
    return q

def differences(values):
    out = []
    while values:
        out.append(values[0])
        values = [b-a for a,b in zip(values, values[1:])]
    return out

print("W:", W)
A = gamma(7,7,0)
B = gamma(7,7,7**6)
print("p=m=7: intercept, slope, full-k gamma, full-k discriminant:",
      A, tuple(b-a for a,b in zip(A,gamma(7,7,1))), B, disc(B))

# m=7+u, p=m+v. Each gamma endpoint has bidegree at most (12,6)
# in (u,v), hence each q_i has bidegree at most (48,24).
# Its exact Newton coefficients multiply binom(u,i)*binom(v,j).
grid = [[pencil(7+u+v,7+u) for v in range(25)] for u in range(49)]
for s in range(5):
    rows = [differences([q[s] for q in row]) for row in grid]
    coeff = {(i,j): a for j in range(25)
             for i,a in enumerate(differences([row[j] for row in rows]))}
    neg = [(ij,a) for ij,a in coeff.items() if a<0]
    print("q", s, "constant", coeff[0,0], "positive/zero/negative counts",
          sum(a>0 for a in coeff.values()), sum(a==0 for a in coeff.values()),
          len(neg), "first negative", neg[:1])
```
