```python
from math import comb
from mpmath import iv
from mpmath.libmp import to_int, round_floor, round_ceiling

iv.dps = 60
K, N = 8192, 6
zero, one = iv.mpf(0), iv.mpf(1)

def divided_powers(t, n):
    v = [one]
    for j in range(1, n + 1):
        v.append(v[-1] * t / j)
    return v

# h(t) = frac(exp(t)), Jg(t) = integral_0^t g.
# I[j] = integral h J^j h exp(-t) dt; A[j] replaces J^j h by t^j/j!.
I, A, H = ([zero] * (N + 1) for _ in range(3))
T = zero
for k in range(1, K):
    L = iv.log(one + one/k)
    p = divided_powers(L, N + 1)
    t = divided_powers(T, N)
    # D[j] = integral_0^L (1-exp(-q)) q^j/j! dq.
    D = [p[j+1] - 1 + (one*k/(k+1))*sum(p[:j+1]) for j in range(N+1)]
    for j in range(N+1):
        I[j] += sum(H[j-i]*D[i] for i in range(j)) + 1 - k*(L + sum(D[:j+1]))
        A[j] += sum(t[j-i]*D[i] for i in range(j+1))
    H = [zero] + [
        sum(H[j-i]*p[i] for i in range(j)) + 1 - k*sum(p[1:j+1])
        for j in range(1, N+1)
    ]
    T += L

# For q >= 0, the primitive of h(log K + q) - 1/2 lies in [-1/(8K),0]:
# integrate frac(x)-1/2 against dx/x using the periodic primitive
# frac(x)*(frac(x)-1)/2. Each exp(-q)*q^j/j! has total variation <= 2.
mass = one/2 + iv.mpf([-1, 1])/(4*K)
t = divided_powers(T, N)
for j in range(N+1):
    A[j] += mass * sum(t[:j+1]) / K
    if j:
        I[j] += (mass*(sum(H[1:j+1]) + one/2) + iv.mpf([-1, 0])/(8*K))/K
# The periodic primitive (frac(x)^3-frac(x))/3 lies in [-1/3,0].
I[0] += one/(3*K) + iv.mpf([-1, 0])/(3*K*K)

# Multiplication by w on Laguerre coefficients acts as Id-J.
r = [1 + I[0]]
for k in range(1, N+1):
    r.append(sum((-1)**j * comb(k,j) * I[j] for j in range(k+1))
             - sum((-1)**j * comb(k-1,j) * A[j] for j in range(k)))

def enclosure(x):
    lo, hi = (10**8*x)._mpi_
    return (to_int(lo, round_floor), to_int(hi, round_ceiling))

print("All endpoints in units of 10^-8. Gram first row:", list(map(enclosure, r)))
Q, E = [one], r[0]
print("degree 0: optimal squared norm minus 1:", enclosure(E-1))
for n in range(1, N+1):
    kappa = -sum(Q[j]*r[n-j] for j in range(n))/E
    Q = [one] + [Q[j] + kappa*Q[n-j] for j in range(1,n)] + [kappa]
    E = E*(1-kappa**2)
    print("degree", n, "optimal squared norm minus 1:", enclosure(E-1),
          "minimizing nonconstant coefficients:", list(map(enclosure, Q[1:])))
```
