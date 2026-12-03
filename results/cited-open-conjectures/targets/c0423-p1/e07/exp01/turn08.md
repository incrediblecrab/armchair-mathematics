```python
from fractions import Fraction as Q
from math import gcd, isqrt, prod, factorial
import numpy as np
from sympy import factorint, primerange, sqrt_mod

# Improve the strip-multiplicity bound in turn 6. At fixed z the vectors
# (cz+d)/sqrt(Im z), c in 50Z, form a lattice of covolume N=50.
# Only primitive bottom rows with d odd count, up to sign. Let lambda be
# the shortest lattice length and H=R*lambda/N, R^2=1/y. Complete a
# shortest vector to a basis. Row j>=1 has chord length
# 2R sqrt(1-(j/H)^2); row 0 contributes at most one primitive direction.
#
# If the shortest vector has odd d, only every second point on each row
# can count. Monotone integral comparison bounds the total by
# 1+H+(pi/4)*R^2/N. Otherwise only odd rows j can count. For m such
# rows, mean(j^2)=(4m^2-1)/3. By Cauchy and 2v sqrt(1-v^2)<=1,
# 2 sum_j sqrt(1-(j/H)^2)/H <= m/sqrt(mean(j^2)) <= 1.
# Thus multiplicity <= 1+H+R^2/N in both cases. Minkowski gives
# lambda^2 <= 4N/pi < 2N. With y=s/(4pi) this proves
# M(s) <= P*(1+A/sqrt(s)+B/s), P=4pi||f||^2,
# A=sqrt(8pi/N), B=4pi/N.
pi_lo, pi_hi = Q(333,106), Q(355,113)
A,B = Q(71,100), Q(252,1000)
assert A*A >= 8*pi_hi/50 and B >= 4*pi_hi/50
C1 = 1+A+B
PK2 = 2*60*Q(5980277,6250000)*Q(2239464418345574,10**15)/(6*pi_lo)

# For u>=1 use M(x+u)<=P*C1*exp(1-u). Integrating M(x+u) against
# du/sqrt(pi*u) bounds sum |a(n)|^2 exp(-xn)/n^(3/2) by
# P sqrt(pi/x) [B+(2+C1+A log(9/x))*sqrt(x)/pi].
# Indeed int_0^1 du/sqrt(u(x+u))=2 asinh(1/sqrt(x))<=log(9/x).
# With x=pi/(10t) the error decreases for t>=T. Bound it at T.
T = 100_000_000
assert sum(Q(22**j,factorial(j)) for j in range(60)) > 30*T
C = B+(2+C1+22*A)/isqrt(30*T)
def up(x, den=10**8):
    return Q(-((-x.numerator*den)//x.denominator),den)
print("T, Laplace bracket upper, 40 P K^2 times bracket upper:",
      T,up(C),up(40*PK2*C),flush=True)

# Cauchy-Schwarz, with the second norm restricted to (n,k)=1 as in
# turn 7, gives d^4/t^2 <= 40 P K^2 C (phi(k)/k + E/sqrt(10t)).
def bound(t, ps):
    assert t >= T and all(10*t % p == 0 for p in ps)
    signed_divs = [(1,1)]
    for p in ps:
        signed_divs += [(p*d,-mu) for d,mu in signed_divs]
    scale = 10**6
    E = sum(Q(2*scale,isqrt(d*scale**2)) for d,mu in signed_divs if mu < 0)
    return 40*PK2*C*(prod(Q(p-1,p) for p in ps)+E*scale/isqrt(10*t*scale**2))/81

def ceil_fourth_milli(v):
    k = isqrt(isqrt(v.numerator*10**12//v.denominator))
    return k+int(Q(k,1000)**4 < v)
for t,ps in [(100000002,[2,5]),(100000082,[2,5,7]),(2002000182,[2,3,5,7])]:
    # Round up to a multiple of the ramified primes for a uniform threshold.
    m = prod(p for p in ps if p not in (2,5))
    t = ((t+m-1)//m)*m
    v = bound(t,ps)
    print("for t >=",t,"and k =",prod(ps),"sufficient 1000*h/sqrt(t) >=",
          ceil_fourth_milli(v), "strict upper on miss fourth ratio:",up(v))

bands = [(5_000_000,16),(100_100_000,2)]
width = 21_000_000
limitA = isqrt(4*(20*(max(x for x,_ in bands)+width)+2)//3)
primes = list(primerange(2,limitA+1))
pp = np.array(primes)
spf = np.arange(limitA+1,dtype=np.int32)
for p in reversed(primes):
    spf[p::p] = p
core = np.ones(limitA+1,dtype=np.int32)
simple = np.zeros(limitA+1,dtype=bool)
omega = np.zeros(limitA+1,dtype=np.int8)
for a in range(2,limitA+1):
    p = int(spf[a])
    u = a//p
    simple[a] = u%p != 0
    core[a] = u if simple[a] else core[u]
    omega[a] = 1+omega[core[a]]
groups = [np.flatnonzero(omega == j) for j in range(1,int(omega.max())+1)]
def rho(t):
    split = np.zeros(limitA+1,dtype=bool)
    ram = np.zeros_like(split)
    split[pp] = [p!=2 and pow(-t,(p-1)//2,p)==1 for p in primes]
    ram[pp] = t%pp == 0
    local = 2*split[spf].astype(np.int32)+(ram[spf] & simple)
    counts = np.ones(limitA+1,dtype=np.int32)
    for I in groups:
        counts[I] = local[I]*counts[core[I]]
    return counts

def class_number(t, counts):
    H = int(counts[1:isqrt(t)+1].sum())
    for a in range(isqrt(t)+1,isqrt(4*t//3)+1):
        if counts[a]:
            rr = sqrt_mod(-t,a,all_roots=True)
            assert len(rr) == counts[a]
            for b in rr:
                b = b-a if 2*b>a else b
                c = (t+b*b)//a
                H += int(a<c or (a==c and b>=0))
    return H

for lo,c in bands:
    ns = np.arange(lo+1+(c-lo-1)%21,lo+width+1,21,dtype=np.int64)
    for p in primerange(11,44):
        split = np.array([pow((-20*j-2)%p,(p-1)//2,p)==1 for j in range(p)])
        ns = ns[split[ns%p]]
    records = []
    for nn in ns:
        n = int(nn)
        m = 10*n+1
        fac = factorint(m)
        if max(fac.values()) != 1:
            continue
        t = 2*m
        cnt = rho(t)
        L = int(cnt[1:isqrt(t)+1].sum())
        U = int(cnt[1:isqrt(4*t//3)+1].sum())
        fixed = [2,5,7] if c==16 else [2,3,5,7]
        extra = sorted(set(fac)-set(fixed))
        v,k = min((bound(t,ps),prod(ps)) for mask in range(1<<len(extra))
                  for ps in [fixed+[p for j,p in enumerate(extra) if (mask>>j)&1]])
        records.append((Q(L**4,t*t)/v,n,t,L,U,k,v))
    sure = sum(r[0]>1 for r in records)
    impossible = sum(Q(U**4,t*t)<=v for _,n,t,L,U,k,v in records)
    print("band (lo,hi], n mod 21, squarefree tested, excluded by h_lower alone,"
          " definitely below sufficient threshold, undecided by h bracket:",
          lo,lo+width,c,len(records),sure,impossible,len(records)-sure-impossible,flush=True)
    _,n,t,L,U,k,v = max(records)
    H = class_number(t,rho(t))
    print("strongest: n,t,factor(m),h_lower,h_exact,h_upper,k,exact lower fourth ratio,"
          " upper bound for a miss:",n,t,factorint(t//2),L,H,U,k,Q(L**4,t*t),up(v))
```
