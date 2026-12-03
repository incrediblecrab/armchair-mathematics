```python
from functools import lru_cache
from itertools import combinations
from math import comb, factorial, isqrt, prod

ranks = range(11, 19)
gaps = [*range(4, 41), 64, 96]
R = max(ranks)
cases = [(r, m) for r in ranks for m in gaps]
degree = {(r, m): r*(r+1)+2*m for r, m in cases}
values = {case: [] for case in cases}
L = max(degree.values())//2
S = 2*(isqrt(L)+1)
N = max(gaps)+2*R

def exact(x, y):
    q, rem = divmod(x, y)
    assert rem == 0
    return q

# Fix a+b=S and vary u=ab. Pairing factors h and n+1-h in (8.4)
# makes the determinant a polynomial of degree at most D/2 in u.
def moments(u):
    out = []
    for n in range(N+1):
        z = (n//2+1)*S if n % 2 else 1
        for h in range(1, n//2+1):
            z *= h*(n+1-h)*S*S + (n+1-2*h)**2*u
        out.append(z)
    return out

def sample(u):
    M = moments(u)
    Q = [[1]]
    H = [1]

    @lru_cache(None)
    def T(j, i):
        return sum(c*M[i+2+k] for k, c in enumerate(Q[j]))

    # Q_j = H_j times the degree-j monic orthogonal polynomial for
    # x^i -> M[i+2]. H_j is its j-by-j leading moment determinant.
    for j in range(R):
        h, g = H[j], T(j, j)
        assert g > 0
        H.append(g)
        if j+1 == R:
            break
        p = Q[j]
        prev = Q[j-1] if j else []
        alpha_num = T(j, j+1)*h - (T(j-1, j)*g if j else 0)
        A, B, den = g*h, g*g, h*h
        nxt = [
            exact((A*p[k-1] if k else 0) - alpha_num*p[k]
                  - (B*prev[k] if k < len(prev) else 0), den)
            for k in range(j+1)
        ] + [g]
        Q.append(nxt)

    for r, m in cases:
        if 2*u > degree[r, m]:
            continue
        d, i = r-2, m+r-2
        # The cached signed cofactor for p<q is the (p,q) entry
        # of Q_d wedge Q_{d+1}, divided by H_{d+1}. Contracting
        # before forming the wedge gives the same full Laplace sum.
        z = exact(T(d, i)*T(d+1, i+1) - T(d, i+1)*T(d+1, i), H[d+1])
        values[r, m].append(z)
    T.cache_clear()

for u in range(L+1):
    sample(u)
print("Completed exact samples for all target minors.", flush=True)

def interpolate(vals):
    a = vals[:]
    newton = []
    for k in range(len(vals)):
        newton.append(exact(a[0], factorial(k)))
        a = [v-u for u, v in zip(a, a[1:])]
    p = [newton[-1]]
    for k in reversed(range(len(newton)-1)):
        p = ([newton[k]-k*p[0]]
             + [p[j-1]-k*p[j] for j in range(1, len(p))]
             + [p[-1]])
    return p

def direct_det(A):
    A = [row[:] for row in A]
    prev = 1
    for j in range(len(A)-1):
        pivot = A[j][j]
        for i in range(j+1, len(A)):
            for h in range(j+1, len(A)):
                A[i][h] = exact(pivot*A[i][h] - A[i][j]*A[j][h], prev)
        prev = pivot
    return A[-1][-1]

choose = [[comb(n, k) for k in range(n+1)] for n in range(2*L+1)]
spow = [S**j for j in range(2*L+1)]
total = zeros = nonrising = 0

for r in ranks:
    count = 0
    for m in gaps:
        D = degree[r, m]
        U = interpolate(values[r, m])
        # Homogeneity restores the two-variable expression:
        # det = sum_j gamma_j (ab)^j (a+b)^(D-2j).
        gamma = [exact(v, spow[D-2*j]) for j, v in enumerate(U)]
        half = [sum(gamma[j]*choose[D-2*j][k-j] for j in range(k+1))
                for k in range(D//2+1)]
        coeff = half + half[-2::-1]
        I = [*range(r-2), m+r-2, m+r-1]
        J = list(range(2, r+2))
        assert coeff[0] == (prod(factorial(i+2) for i in I) *
                            prod(j-i for i, j in combinations(I, 2)))
        if m == 4:
            W = [prod(2*h+3*(n+1-h) for h in range(1, n+1))
                 for n in range(max(I)+max(J)+1)]
            assert sum(c*2**(D-k)*3**k for k, c in enumerate(coeff)) == direct_det(
                [[W[i+j] for j in J] for i in I])
        for k, c in enumerate(coeff):
            if c < 0:
                print("NEGATIVE (r,m,k,c):", (r, m, k, c))
                print("I =", I, "J =", J, "monomial exponents =", (D-k, k))
                raise SystemExit
        count += D+1
        zeros += coeff.count(0)
        nonrising += sum(y <= x for x, y in zip(half, half[1:]))
    total += count
    print("rank", r, "full minors", len(gaps), "coefficients", count, flush=True)
print("Total full minors, coefficients, zeros, nonrising steps before midpoint:",
      len(cases), total, zeros, nonrising)
```
