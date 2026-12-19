```python
import os
for key in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[key] = "1"

import itertools
from fractions import Fraction as F
import numpy as np
from scipy.optimize import differential_evolution

S = np.array([(1,) + s for s in itertools.product((-1, 1), repeat=5)], dtype=float)
beta = F(15, 8)
rng = np.random.default_rng(61453)

# Optimize the full 6-by-6 transverse Gram; no transverse rank restriction.
# M is proportional to the derivative with respect to the effective Gram.
def optimize(q, U):
    a = U[:, 0].copy()
    G = U[:, 1:] @ U[:, 1:].T
    prev = -1.
    for step in range(1600):
        C = q*np.outer(a, a) + (1-q)*G
        t = np.sqrt(np.maximum(np.sum((S @ C)*S, axis=1), 1.e-24))
        val = np.mean(t)
        if step % 8 == 0:
            if abs(val-prev) < 2.e-13:
                break
            prev = val
        M = (S.T/t) @ S / 32
        a1 = q*(M @ a)
        G1 = (1-q)**2*(M @ G @ M)
        d = np.sqrt(np.maximum(a1*a1 + np.diag(G1), 1.e-40))
        a = a1/d
        G = G1/np.outer(d, d)
        G = .5*(G+G.T)
    return val, np.sort(np.abs(a))[::-1]

# A cheaper OUTER bound for the same Gram SDP. Condition on K=sum of
# the first five signs and on s6; use conditional RMS in each of 6 cells.
# mu = mean(a[:5]), b=a6. V=sum(a[:5]-mu)^2 is maximized at fixed
# (mu,b) by filling [b,1] coordinates successively. u=||mean(v[:5])||^2.
# The conditional RMS uses only these moments and mean(v[:5]) dot v6.
def grouped(x, q):
    b, f, h = x
    mu = b+(1-b)*f
    kfull = min(5, int(5*f))
    tail = 5*f-kfull
    V = (1-b)**2 * max(0., kfull+tail**2-5*f*f)
    u = max(0., 1-mu**2)*h
    A = q*mu**2 + (1-q)*u
    C = q*b*b + (1-q)*(1-b*b)
    D = (2*q-1)*V + (1-q)*5*(1-mu**2-u)
    L = max(0., q*mu*b-(1-q)*np.sqrt(max(0., u*(1-b*b))))
    total = 0.
    for k, p in ((1, 10/16), (3, 5/16), (5, 1/16)):
        mid = k*k*A+C+(25-k*k)*D/20
        total += .5*p*(np.sqrt(max(0., mid+2*k*L))+
                         np.sqrt(max(0., mid-2*k*L)))
    return total

print("Exploration only: q, Gram best, longitudinal profile, grouped outer-bound search")
for qr in (F(3,5), F(5,8), F(2,3), F(3,4), F(4,5), F(7,8),
           F(15,16), F(31,32), F(127,128), F(1023,1024), F(9999,10000)):
    q = float(qr)
    starts = []
    for k in range(7):
        a = np.where(np.arange(6)<k, .998, .002)
        starts.append(np.column_stack((a, np.diag(np.sqrt(1-a*a)))))
    for _ in range(8):
        U = rng.normal(size=(6,7))
        U[:,0] *= rng.choice([1., 4., 16.])
        starts.append(U/np.linalg.norm(U, axis=1)[:,None])
    v, a = max((optimize(q,U) for U in starts), key=lambda row:row[0])
    opt = differential_evolution(lambda x:-grouped(x,q), [(0,1)]*3,
                                 seed=165, popsize=12, maxiter=120, tol=1.e-9)
    print(str(qr), f"{v:.10f}", np.round(a,5).tolist(),
          f"{-opt.fun:.10f}", np.round(opt.x,5).tolist(), flush=True)

# Exact uniform endpoint certificate. Put e_j=1-a_j, D=sum(e_j),
# B=tr G <= sum(2e_j-e_j^2), r=(1-q)/q, m=sum(s).
# If e5 >= 1/20, B <= 1+10e5; scalar stability and the triangle
# inequality suffice when (1-q)(1+10e5) <= (3 e5/8)^2.
# The ratio e^2/(1+10e) is increasing.
eta = F(1,4608)
e = F(1,20)
assert eta*(1+10*e) <= (3*e/8)**2

# Otherwise D<=5/4 and B<=1+5(2e-e^2). On m != 0 the axial sign
# does not change. E[1_{m!=0}|s.a|]=beta-(5/16)D. The additive
# correction in units sqrt(q) is at most r B lambda/2, by the tangent
# to sqrt at |s.a| and |s.a| >= |m|-D. Compute lambda exactly.
Dmax = 1+5*e
Bmax = 1+5*(2*e-e**2)
signs = [(1,) + s for s in itertools.product((-1,1), repeat=5)]
weights = [F(1, abs(sum(s))-Dmax) if sum(s) else F(0) for s in signs]
diag = sum(weights)/32
off = sum(w*s[0]*s[1] for w,s in zip(weights,signs))/32
lam = max(diag+5*off, diag-off)

# On m=0, |s.a|<=D, and E[ss^T | m=0]=(6I-11^T)/5.
# Conditional RMS <= sqrt(D^2+(6/5)r B) <= D+(6/5)r, since B<=2D.
# D=0 is immediate. Its term (5/16)D cancels the nonzero-shell loss.
p0 = F(sum(sum(s)==0 for s in signs),32)
assert p0 == F(5,16)
cost = p0*F(6,5)+Bmax*lam/2
# beta*(sqrt(1+r)-1)/r = beta/(sqrt(1+r)+1).
# sqrt(1+r) <= 1+r/2 and r <= eta/(1-eta).
allow = beta/(2+eta/(2*(1-eta)))
assert cost < allow
print("EXACT endpoint: all sorted a and PSD G for 1-q <=", eta,
      "Dmax", Dmax, "Bmax", Bmax, "lambda", lam,
      "transverse cost", cost, "< available", allow)

# An exactly optimized family throughout the searched interval: k axial
# unit decoders, 6-k purely transverse decoders. Conditional Jensen is
# tight with G=diag(0_k,1_{6-k}). Print exact isolating rational upper
# endpoints over a q grid: integer square roots only, no float rounding.
from math import isqrt, comb
def upper_sqrt(x, den=2**24):
    z = x.numerator*den**2
    n = isqrt(z//x.denominator)
    return F(n + (n*n*x.denominator < z), den)
for k in range(7):
    best = (F(-1),None)
    for j in range(600,1024):
        q = F(j,1024)
        val = sum(F(comb(k,l),2**k) *
                  upper_sqrt(q*(k-2*l)**2+(1-q)*(6-k)) for l in range(k+1))
        if val > best[0]:
            best = (val,q)
    assert best[0] < beta
    print("EXACT grid k",k,"largest certified upper",best[0],"at q",best[1])
```
