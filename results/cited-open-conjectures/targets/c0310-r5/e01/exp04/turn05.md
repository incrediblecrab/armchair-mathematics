```python
from functools import lru_cache
from math import comb, factorial, isqrt, prod
from itertools import combinations
import sys

sys.set_int_max_str_digits(0)
ranks = range(3, 15)
gaps = (128, 192, 256, 384, 512)
R = max(ranks)
cases = [(r, m) for r in ranks for m in gaps]
D = {(r, m): r*(r+1)+2*m for r, m in cases}
L = max(D.values())//2
S = 2*(isqrt(L)+1)
values = {case: [] for case in cases}

def exact(x, y):
    q, rem = divmod(x, y)
    assert rem == 0
    return q

# Fix a+b=S. Each paired factor in (8.4) is linear in u=ab.
needed = set(range(2*R+1))
for r, m in cases:
    needed.update(range(m+r, m+2*r+1))
pairs = {n: [(h*(n+1-h)*S*S, (n+1-2*h)**2)
             for h in range(1, n//2+1)] for n in needed}

def sample(u):
    Q, H = [[1]], [1]
    @lru_cache(None)
    def moment(n):
        return ((n//2+1)*S if n % 2 else 1)*prod(x+y*u for x, y in pairs[n])
    @lru_cache(None)
    def T(j, i):
        return sum(c*moment(i+2+k) for k, c in enumerate(Q[j]))

    for j in range(R-1):
        h, g = H[j], T(j, j)
        assert g > 0
        H.append(g)
        alpha = T(j, j+1)*h - (T(j-1, j)*g if j else 0)
        p = Q[j]
        Q.append([exact((g*h*p[k-1] if k else 0) - alpha*p[k]
                        - (g*g*Q[j-1][k] if k < j else 0), h*h)
                  for k in range(j+1)] + [g])

    for r, m in cases:
        if u <= D[r, m]//2:
            d, i = r-2, m+r-2
            # Contract the two moving rows with the signed complementary cofactors.
            z = exact(T(d, i)*T(d+1, i+1)-T(d, i+1)*T(d+1, i), H[d+1])
            values[r, m].append(z)
    moment.cache_clear()
    T.cache_clear()

for u in range(L+1):
    sample(u)
print("Wide-gap interpolation samples complete.", flush=True)

facts = [factorial(j) for j in range(L+1)]
spow = [S**j for j in range(2*L+1)]
choose = [[comb(n, k) for k in range(n//2+1)] for n in range(2*L+1)]

def reconstruct(v, degree):
    newton = []
    for k in range(len(v)):
        newton.append(exact(v[0], facts[k]))
        v = [y-x for x, y in zip(v, v[1:])]
    p = [newton[-1]]
    for k in reversed(range(len(newton)-1)):
        p = ([newton[k]-k*p[0]] +
             [p[j-1]-k*p[j] for j in range(1, len(p))] + [p[-1]])
    gamma = [exact(c, spow[degree-2*j]) for j, c in enumerate(p)]
    # [a^(degree-k)b^k] sum_j gamma_j (ab)^j (a+b)^(degree-2j)
    half = [sum(gamma[j]*choose[degree-2*j][k-j] for j in range(k+1))
            for k in range(degree//2+1)]
    return half + half[-2::-1]

def det(A):
    prev = 1
    for j in range(len(A)-1):
        pivot = A[j][j]
        assert pivot
        for i in range(j+1, len(A)):
            for k in range(j+1, len(A)):
                A[i][k] = exact(pivot*A[i][k]-A[i][j]*A[j][k], prev)
        prev = pivot
    return A[-1][-1]

# Independent direct evaluation of every original determinant at (a,b)=(1,2).
M2 = {n: prod(h+2*(n+1-h) for h in range(1, n+1)) for n in needed}
total = zeros = nonrising = 0
for m in gaps:
    count = 0
    for r in ranks:
        degree = D[r, m]
        coeff = reconstruct(values[r, m], degree)
        I = [*range(r-2), m+r-2, m+r-1]
        J = list(range(2, r+2))
        assert coeff[0] == (prod(factorial(i+2) for i in I) *
                            prod(v-u for u, v in combinations(I, 2)))
        assert sum(c << k for k, c in enumerate(coeff)) == det(
            [[M2[i+j] for j in J] for i in I])
        for k, c in enumerate(coeff):
            if c < 0:
                print("NEGATIVE (r,m,k,c):", (r, m, k, c))
                print("I =", I, "J =", J, "monomial exponents =", (degree-k, k))
                raise SystemExit
        count += len(coeff)
        zeros += coeff.count(0)
        nonrising += sum(coeff[k] <= coeff[k-1] for k in range(1, degree//2+1))
    total += count
    print("Gap", m, "complete minors", len(ranks), "coefficients", count, flush=True)
print("Complete wide-gap minors, coefficients, zeros, nonrising steps:",
      len(cases), total, zeros, nonrising)
```
