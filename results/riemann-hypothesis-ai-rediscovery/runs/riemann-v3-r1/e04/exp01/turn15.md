```python
from fractions import Fraction as F
from itertools import accumulate
from math import comb, isqrt
from mpmath import iv
from mpmath.libmp import to_int, round_floor, round_ceiling
from scipy.linalg import solve_toeplitz

# Replace h(t) = frac(exp(t)) by exactly 1/2 for t >= log K.
# Compute the Gram row of this model first; bound the perturbation AFTER
# applying Q, avoiding the 2^n interval-width amplification of turn 1.
iv.dps = 85
K, N, D, B = 1024, 64, 32768, 10**16
z, o = iv.mpf(0), iv.mpf(1)

def dp(t, n):
    a = [o]
    for j in range(1, n+1):
        a.append(a[-1]*t/j)
    return a

I, A, H = ([z]*(N+1) for _ in range(3))
for k in range(1, K):
    L = iv.log(o + o/k)
    p = dp(L, N+1)
    t = dp(iv.log(iv.mpf(k)), N)
    ps = list(accumulate(p))
    d = [p[j+1] - 1 + (o*k/(k+1))*ps[j] for j in range(N+1)]
    ds = list(accumulate(d))
    for j in range(N+1):
        I[j] += sum(H[j-i]*d[i] for i in range(j)) + 1 - k*(L+ds[j])
        A[j] += sum(t[j-i]*d[i] for i in range(j+1))
    H = [z] + [sum(H[j-i]*p[i] for i in range(j)) + 1 - k*(ps[j]-1)
               for j in range(1,N+1)]

ts = list(accumulate(dp(iv.log(iv.mpf(K)), N)))
hs = list(accumulate(H))
for j in range(N+1):
    A[j] += ts[j]/(2*K)
    I[j] += (hs[j]+o/2)/(2*K)

def bracket(v):
    l, h = (B*v)._mpi_
    return (to_int(l, round_floor), to_int(h, round_ceiling))

r = [bracket(1+I[0])]
for k in range(1,N+1):
    r.append(bracket(sum((-1)**j*comb(k,j)*I[j] for j in range(k+1))
                     - sum((-1)**j*comb(k-1,j)*A[j] for j in range(k))))
print("model Gram max enclosure width:", max(h-l for l,h in r), "/", B)
mid = [(l+h)/(2*B) for l,h in r]

def sqrt_up(x, scale=10**12):
    assert x >= 0
    return F(1+isqrt((scale**2*x.numerator)//x.denominator), scale)

best = None
for n in (6, 12, 24, 32, 48, 64):
    # Floating point only proposes a polynomial; the certificate below uses
    # its dyadic coefficients and outward rational Gram bounds, not optimality.
    coef = solve_toeplitz(mid[:n], [-v for v in mid[1:n+1]])
    q = [D]+[int(round(D*x)) for x in coef]
    corr = [sum(x*x for x in q)] + [
        2*sum(q[j]*q[j+k] for j in range(n+1-k)) for k in range(1,n+1)]
    model = F(sum(max(l*c,h*c) for c,(l,h) in zip(corr,r)), B*D**2)-1

    # d = h-h_model vanishes before T=log K. Its weighted L² norm
    # is <= 1/(2 sqrt K), and that of Jd is <= 1/(8 K sqrt K):
    # integration by parts with primitive {x}({x}-1)/2 in [-1/8,0]
    # gives |int_K^y ({x}-1/2)dx/x| <= 1/(8K), uniformly in y.
    # Since (1-w)Ud = U(Jd), split Q(w)=Q(1)+(w-1)R(w).
    rem = F(abs(sum(q)), 2*D*isqrt(K))
    rem += F(sum(abs(x) for x in accumulate(reversed(q[1:]))), 8*D*K*isqrt(K))
    upper = (sqrt_up(model)+rem)**2
    radius = isqrt(10**12*upper.denominator//(upper.denominator+upper.numerator))
    while (1+upper)*F(radius,10**6)**2 >= 1:
        radius -= 1
    print("degree",n,"error <",F(1+int(10**8*upper),10**8),
          "excludes closed radius",F(radius,10**6))
    if best is None or upper < best[0]:
        best = (upper,q)
print("best Q numerator, ascending:", best[1], "denominator:", D)
print("exact certified upper bound:", best[0])
```
