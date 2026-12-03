```python
from fractions import Fraction as Q
from math import gcd, isqrt, prod
import numpy as np
from sympy import divisors, factorint, primerange, sqrt_mod

# Refine the previous unconditional bound using the support of the twisted
# Fourier coefficients: if k | rad(10t), only (n,k)=1 contribute.
# a(5n)=0 and the primitive twist character removes primes dividing t.
# For F(x)=sum exp(-xn)/sqrt(n), monotonicity gives
# sqrt(pi/x)-2 <= F(x) <= sqrt(pi/x). Mobius inversion therefore gives
# sum_{(n,k)=1} exp(-xn)/sqrt(n) <= delta*sqrt(pi/x)+E, where
# delta=phi(k)/k and E=2 sum_{d|k,mu(d)=-1} 1/sqrt(d).
# In turn 6 the second Cauchy norm used delta=1/2, E=0, x=pi/(10t).
# Thus a miss now requires 81 h^4/t^2 <= 2 D4 (delta+E/sqrt(10t)).
D4 = Q(22106390187, 100000000)
scale = 10**6

def miss_bound(t, primes):
    div = [(1, 1)]
    for p in primes:
        div += [(p*d, -mu) for d, mu in div]
    delta = prod(Q(p-1, p) for p in primes)
    E = sum(Q(2*scale, isqrt(d*scale**2)) for d, mu in div if mu < 0)
    return 2*D4*(delta+E*scale/isqrt(10*t*scale**2))/81

def ceil_fourth_milli(q):
    x = isqrt(isqrt(q.numerator*10**12//q.denominator))
    return x + (Q(x,1000)**4 < q)

bands = [(5_000_000, 16), (100_100_000, 2)]
width = 21_000_000
for lo, c in bands:
    ps = [2,5,7] if c == 16 else [2,3,5,7]
    b = miss_bound(20*lo+2, ps)
    print("n >", lo, "n mod 21 =", c, "k =", prod(ps),
          "sufficient 1000*h/sqrt(t) strictly above", ceil_fourth_milli(b))

# Independent lower bound for the class number: every root of b^2=-t mod A
# with A<=sqrt(t) gives one reduced form [A,2b,(t+b^2)/A], choosing
# -A < 2b <= A. Since -4t is fundamental these forms are primitive.
B = isqrt(4*(20*(max(x for x,_ in bands)+width)+2)//3)
primes = list(primerange(2, B+1))
spf = np.arange(B+1, dtype=np.int32)
for p in reversed(primes):
    spf[p::p] = p
core = np.ones(B+1, dtype=np.int32)
simple = np.zeros(B+1, dtype=bool)
omega = np.zeros(B+1, dtype=np.int8)
for a in range(2, B+1):
    p = int(spf[a])
    u = a//p
    simple[a] = u % p != 0
    core[a] = u if simple[a] else core[u]
    omega[a] = 1+omega[core[a]]
groups = [np.flatnonzero(omega == j) for j in range(1, int(omega.max())+1)]
pp = np.array(primes)
def root_counts(t):
    split = np.zeros(B+1, dtype=bool)
    ram = np.zeros(B+1, dtype=bool)
    split[pp] = [p != 2 and pow(-t, (p-1)//2, p) == 1 for p in primes]
    ram[pp] = t % pp == 0
    local = 2*split[spf].astype(np.int32) + (ram[spf] & simple)
    rho = np.ones(B+1, dtype=np.int32)
    for I in groups:
        rho[I] = local[I]*rho[core[I]]
    return rho

def exact_h(t, rho):
    H = int(rho[1:isqrt(t)+1].sum())
    for A in range(isqrt(t)+1, isqrt(4*t//3)+1):
        if not rho[A]:
            continue
        roots = sqrt_mod(-t, A, all_roots=True)
        assert len(roots) == rho[A]
        for b in roots:
            if 2*b > A:
                b -= A
            C = (t+b*b)//A
            H += int(C > A or (C == A and b >= 0))
    return H

def r2(k):
    f = factorint(k)
    if any(p%4 == 3 and e%2 for p,e in f.items()):
        return 0
    return 4*prod(e+1 for p,e in f.items() if p%4 == 1)

assert exact_h(22,root_counts(22)) == 2
for lo,c in bands:
    # Select large class numbers where this sufficient condition has its
    # best chance: require all primes 11..43 to split. This is selection
    # only; every claimed exclusion below uses the rigorous lower bound.
    ns = np.arange(lo+1+(c-lo-1)%21, lo+width+1, 21, dtype=np.int64)
    for p in primerange(11,44):
        split = np.array([pow((-20*j-2)%p,(p-1)//2,p) == 1 for j in range(p)])
        ns = ns[split[ns%p]]
    records = []
    for nn in ns:
        n = int(nn)
        m = 10*n+1
        fac = factorint(m)
        if max(fac.values()) != 1:
            continue
        t = 2*m
        rho = root_counts(t)
        Hlo = int(rho[1:isqrt(t)+1].sum())
        Hhi = int(rho[1:isqrt(4*t//3)+1].sum())
        assert Hlo <= Hhi
        fixed = [2,5,7] if c == 16 else [2,3,5,7]
        extra = sorted(set(fac)-set(fixed))
        bounds = []
        for mask in range(1<<len(extra)):
            ps = fixed+[p for i,p in enumerate(extra) if mask>>i & 1]
            bounds.append((miss_bound(t,ps),prod(ps)))
        limit,k = min(bounds)
        L,U = Q(Hlo**4,t*t), Q(Hhi**4,t*t)
        records.append((L/limit,n,t,Hlo,Hhi,k,limit,L > D4/81,U <= limit))
    assert records
    print("band (lo,hi], residue mod 21, selected, squarefree, "
          "excluded by coarse / refined lower-h certificate, definitely below refined threshold:",
          lo, lo+width, c, len(ns), len(records), sum(r[-2] for r in records),
          sum(r[0]>1 for r in records), sum(r[-1] for r in records), flush=True)
    _,n,t,Hlo,Hhi,k,limit,_,_ = max(records)
    H = exact_h(t,root_counts(t))
    f = 2*sum(r2(t-25*w*w) for w in range(isqrt(t)//5+1))-r2(t)
    d,rem = divmod(5*f-12*H,4)
    assert Hlo <= H <= Hhi and rem == 0
    print("best spectral exclusion: n,t,factor(m),h_lower,h_exact,h_upper,k,rf,d,S:",
          n,t,factorint(t//2),Hlo,H,Hhi,k,f,d,Q(-d,3*H))
    print("fourth-power comparison: h_lower^4/t^2 =",Q(Hlo**4,t*t),
          "; rigorous miss upper bound <",Q(limit.numerator*10**8//limit.denominator+1,10**8))
    if not f:
        print("FULL MISS CERTIFICATE:",[(w,next((p,e) for p,e in
              factorint(t-25*w*w).items() if p%4 == 3 and e%2))
              for w in range(isqrt(t)//5+1)])
```
