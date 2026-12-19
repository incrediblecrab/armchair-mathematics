```python
from functools import cache
from fractions import Fraction
from math import comb, factorial, prod

A = 74
Ls = range(18, 37)
lo, hi = 18**2 - 18 - 1, 36**2 + 36 + 1
fac = [factorial(j) for j in range(2*A + 1)]

# Generate the interpolation nodes without assuming any saved LIS rows.
# By first-row Jacobi-Trudi expansion, f^(t-a,mu) is the s_mu coefficient
# of [z^a](1+p_1*z)^t E(-z), where E generates elementary symmetrics.
# RSK thus gives Q_a as the squared Hall norm of that coefficient.
# E(-z)=exp(-sum_{k>=1} p_k*z^k/k). At degree h its k>=2 factor
# has squared norm !h/h!, by power-sum orthogonality (no 1-cycles).
der = [1, 0]
for h in range(2, A+1):
    der.append((h-1)*(der[h-1] + der[h-2]))
weights = [[comb(a, j)*der[a-j] for j in range(a+1)] for a in range(A+1)]

@cache
def squares(t):
    # T_j = j! [u^j](1+u)^t exp(-u).
    T = [1, t-1]
    for j in range(1, A):
        T.append((t-j-1)*T[j] - j*T[j-1])
    return tuple(v*v for v in T)

def node(t, a):
    assert t >= 2*a
    num = sum(w*s for w, s in zip(weights[a], squares(t)))
    q, rem = divmod(num, fac[a])
    assert rem == 0
    return q

# Independently check the node formula against ordinary hook products.
def parts(n, bound):
    if n == 0:
        yield ()
    for v in range(min(n, bound), 0, -1):
        for tail in parts(n-v, v):
            yield (v,) + tail

def hook_dim(lam):
    heights = [sum(w > j for w in lam) for j in range(lam[0])]
    hooks = prod(w-j-1 + heights[j]-i
                 for i, w in enumerate(lam) for j in range(w))
    f, rem = divmod(factorial(sum(lam)), hooks)
    assert rem == 0
    return f

for a in range(1, 13):
    for t in (2*a, 3*a, 4*a+1):
        assert node(t, a) == sum(hook_dim((t-a,) + mu)**2 for mu in parts(a, a))

# Newton forward interpolation from precisely t=2a,...,4a.
rows = [[1]*(A+1) for _ in range(hi-lo+1)]
for a in range(1, A+1):
    v = [node(t, a) for t in range(2*a, 4*a+1)]
    delta = []
    while v:
        delta.append(v[0])
        v = [y-x for x, y in zip(v, v[1:])]
    assert delta[-1] == fac[2*a] // fac[a]
    for t in range(2*a, hi+1):
        if t >= lo:
            rows[t-lo][a] = delta[0]
        for j in range(2*a):
            delta[j] += delta[j+1]
    for t in (lo, hi):
        assert rows[t-lo][a] == node(t, a)

@cache
def coefficients(N, r):
    u, v, w = rows[N-lo-1:N-lo+2]
    B = sum(v[a]*v[r-a] for a in range(r+1))
    C = sum(u[a]*w[r-a] for a in range(r+1))
    assert B > 0
    return B, C-B

seen = {}
minima = []
total = 0
print("L | minimizing (N,r) | floor(10^12 * exact minimum)")
for L in Ls:
    best, args = None, []
    for N in range(L*L-L, L*L+L+1):
        for r in range(2*L-2, 2*L+3):
            total += 1
            B, D = coefficients(N, r)
            seen[N, r] = (D > 0) - (D < 0)
            M = Fraction(N*N*D, r*B)
            if best is None or M < best:
                best, args = M, [(N, r)]
            elif M == best:
                args.append((N, r))
    minima.append((best, L, args))
    print(L, args, best.numerator*10**12 // best.denominator)

print("window tests:", total, "distinct (N,r):", len(seen),
      "distinct positive/zero/negative:",
      tuple(sum(v == s for v in seen.values()) for s in (1, 0, -1)))
M, L, args = min(minima)
N, r = args[0]
B, D = coefficients(N, r)
print("global minimizing (L,N,r,d):", (L,N,r,2*N-r))
print("global exact scaled margin:", M)
print("at global minimum: [x^d]P_N^2 =", B)
print("at global minimum: [x^d](P_(N-1)P_(N+1)-P_N^2) =", D)
```
