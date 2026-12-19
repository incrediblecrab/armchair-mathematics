```python
from fractions import Fraction
from math import comb

# Count even the outsiders that meet every retained star member but might
# not meet one another. This upper-bounds the three generators jointly.
K = 64
C = [comb(2*j, j) // (j+1) for j in range(8*K + 5)]
f = (1, -2, 1, -2)
powers = [(1,)]
for s in range(2*K):
    p = powers[-1]
    h = [0] * (len(p) + 3)
    for i, x in enumerate(p):
        for j, y in enumerate(f):
            h[i+j] += x*y
    powers.append(tuple(h))

def counts(a, b):
    N = 4*(a+b) + 3
    def avoid(s):
        return sum(x*C[N-j] for j, x in enumerate(powers[s]))
    def outside(s):
        return C[N+1-3*s] - C[N-3*s]
    L = avoid(a) + avoid(b) - avoid(a+b)
    U = outside(a) + outside(b) - outside(a+b)
    return C[N], L, U

# Independent polygon recurrence. Requiring a chord is equivalent to
# forbidding every chord crossing it, since a triangulation is maximal.
def crosses(x, y):
    i, j = x
    k, l = y
    return i < k < j < l or k < i < l < j

def polygon(n, required=(), forbidden=()):
    required = tuple(required)
    forbidden = set(forbidden)
    dp = [[0]*n for _ in range(n)]
    for i in range(n-1):
        dp[i][i+1] = 1
    for gap in range(2, n):
        for i in range(n-gap):
            j = i+gap
            edge = (i, j)
            if edge not in forbidden and not any(crosses(edge, q) for q in required):
                dp[i][j] = sum(dp[i][k]*dp[k][j] for k in range(i+1, j))
    return dp[0][-1]

def marks(u):
    return {(u, u+2), (u+2, u+4), (u, u+4)}

assert polygon(5, forbidden={(0, 2), (2, 4)}) == 2

for a, b in [(3, 3), (3, 4), (4, 4), (4, 7), (7, 3)]:
    N = 4*(a+b) + 3
    n = N + 3
    e = (0, 2)
    starts = [4+4*i for i in range(a+b)]
    A = set.union(*(marks(u) for u in starts[:a]))
    B = set.union(*(marks(u) for u in starts[a:]))
    S = polygon(n, [e])
    L = polygon(n, [e], A) + polygon(n, [e], B) - polygon(n, [e], A | B)
    U = polygon(n, A, [e]) + polygon(n, B, [e]) - polygon(n, A | B, [e])
    assert (S, L, U) == counts(a, b)

    # A directly countable subset of the losses: two shifted ears per
    # cell in the smaller pool cross all its marks, while preserving e.
    small = starts[:a] if a <= b else starts[a:]
    blockers = {(i, i+2) for u in small for i in (u+1, u+3)}
    assert all(any(crosses(q, h) for h in blockers) for u in small for q in marks(u))
    assert polygon(n, blockers | {e}) == C[N-2*len(small)]
    print(f"a={a} b={b} n={n}: star={S} lost={L} eligible_outsiders={U} guaranteed_deficit={L-U}")

worst = None
tested = 0
for a in range(3, K+1):
    for b in range(a, K+1):
        N = 4*(a+b) + 3
        S, L, U = counts(a, b)
        assert L >= C[N-2*a] > 6*C[N-3*a] > U > 0
        row = (Fraction(L, U), a, b)
        if worst is None or row < worst:
            worst = row
        tested += 1
print("exact grid: pairs, minimum lost/eligible, attaining (a,b):", tested, *worst)

z = Fraction(1, 4)
p = sum(c*z**i for i, c in enumerate(f))
eta = -z*sum(i*c*z**(i-1) for i, c in enumerate(f) if i)/p
print("capped avoidance base, uncapped two-ear base, whole-pool base, eta:",
      p, (1-z)**2, z**3, eta)
print("balanced k: consecutive ratios of loss/star and eligible/star, floored in millionths")
for k in (3, 8, 16, 32, 63):
    S, L, U = counts(k, k)
    t, l, u = counts(k+1, k+1)
    print(k, 10**6*l*S//(t*L), 10**6*u*S//(t*U))
```
