```python
from fractions import Fraction as Q
from math import factorial, isqrt, prod
import numpy as np
from sympy import factorint, primerange, sqrt_mod

# Use the first Cauchy norm only on odd coefficients. F=f-f(2z) is
# level 100 and has precisely those coefficients since a(2n)=a(n).
# Write P=4*pi*||f||_50^2. Then P_F/P=3/2: in units of ||f||_50^2
# the two squared norms at level 100 are 2 and 1/2; the cross term
# is 1/2 by changing w=2z and summing f(w/2)+f((w+1)/2)=2f(w).
pi0,pi1 = Q(333,106),Q(355,113)
PK2 = 2*60*Q(5980277,6250000)*Q(2239464418345574,10**15)/(6*pi0)
N,Y,L = 100,51,370
tailmass = Q(1,500)
assert sum((2*pi0)**j/factorial(j) for j in range(25)) > 1/tailmass

# In the SL2 fundamental domain write z=x+iy. For y<=Y the lattice
# N*(Z*z+Z)/sqrt(y) has covolume N^2 and a centered fundamental cell
# of radius <=(N/2)*sqrt(y+(1+|x|)^2/y) <= L.
assert 4*L*L >= N*N*(Y+Q(9,4)*Q(6,5))
# In each translated domain, possible bottom rows are primitive and
# reduce mod N to the 40 unit multiples of one primitive row. Each
# such residue in a disk of radius R is bracketed by the areas of disks
# of radii max(R-L,0) and R+L divided by N^2. Count up to sign.
# Inclusion-exclusion removes rows divisible by primes in D, coprime
# to N. Division by d|D permutes the allowed residues. This gives
# beta*(R^2 prod(1-p^-2)+2 L R prod(1+p^-1)+L^2 #{mu(d)=+1}).
beta = 20*pi1/N**2
# Above height Y the norm mass is <= exp(-4*pi*(Y-1)/100) of the
# total: compare Fourier integrals at heights Y and 1 at each cusp;
# every width is <=100. There use the pointwise angular bound
# max(1,pi*R^2/N). Set R^2=4*pi/s and use M_F(s)/P_F = average
# strip multiplicity, for M_F(s)=sum |a_F(n)|^2 exp(-sn)/n.
def strip(ps):
    plus = 1 if not ps else 2**(len(ps)-1)
    c2 = Q(3,2)*(beta*4*pi1*prod(1-Q(1,p*p) for p in ps)
                  + tailmass*4*pi1**2/N)
    c1 = Q(3,2)*beta*2*L*Q(71,20)*prod(1+Q(1,p) for p in ps)
    c0 = Q(3,2)*(beta*L*L*plus+tailmass)
    assert Q(71,20)**2 >= 4*pi1
    return c2,c1,c0

# Integrate the strip bound at s=x+u against du/sqrt(pi*u) up to
# u=1/j^2. Above that use M_F(s)<=M_f(s)<=P/s (turn 6). In units
# P sqrt(pi/x), the result is <= c2 + sqrt(x)/pi *
# (c1 log(9/(j^2*x)) + 2*c0/j + 2*j), x=pi/(10t).
# For x<=x(T) the error increases with x (logarithm >2).
def bracket(T):
    records = []
    for ps in [(),(3,),(3,7),(3,7,11),(3,7,11,13)]:
        c2,c1,c0 = strip(ps)
        for j in (40,60,80,100,120):
            ell = next(e for e in range(1,40)
                       if sum(Q(e**i,factorial(i)) for i in range(55))
                       > Q(90*T,j*j)/pi0)
            assert Q(10*T,j*j) > pi1
            v = c2+(c1*ell+2*c0/j+2*j)/isqrt(30*T)
            records.append((v,ps,j,ell))
    return min(records)

def up(x, den=10**8):
    return Q(-((-x.numerator*den)//x.denominator),den)
def bound(t, ps, C):
    ds = [(1,1)]
    for p in ps:
        ds += [(p*d,-mu) for d,mu in ds]
    scale = 10**6
    E = sum(Q(2*scale,isqrt(d*scale**2)) for d,mu in ds if mu<0)
    return 40*PK2*C*(prod(1-Q(1,p) for p in ps)
                      + E*scale/isqrt(10*t*scale**2))/81

bands = [(5_000_000,16),(100_100_000,2)]
width = 21_000_000
Amax = isqrt(4*(20*(max(x for x,_ in bands)+width)+2)//3)
primes = list(primerange(2,Amax+1))
pp = np.array(primes)
spf = np.arange(Amax+1,dtype=np.int32)
for p in reversed(primes):
    spf[p::p] = p
core = np.ones(Amax+1,dtype=np.int32)
simple = np.zeros(Amax+1,dtype=bool)
omega = np.zeros(Amax+1,dtype=np.int8)
for a in range(2,Amax+1):
    p = int(spf[a])
    u = a//p
    simple[a] = u%p != 0
    core[a] = u if simple[a] else core[u]
    omega[a] = 1+omega[core[a]]
groups = [np.flatnonzero(omega == j) for j in range(1,int(omega.max())+1)]
def rho(t):
    split = np.zeros(Amax+1,dtype=bool)
    ram = np.zeros_like(split)
    split[pp] = [p!=2 and pow(-t,(p-1)//2,p)==1 for p in primes]
    ram[pp] = t%pp == 0
    local = 2*split[spf].astype(np.int32)+(ram[spf] & simple)
    counts = np.ones(Amax+1,dtype=np.int32)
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
    T = 20*lo+2
    C,D,j,ell = bracket(T)
    fixed = [2,5,7] if c==16 else [2,3,5,7]
    uniform = bound(T,fixed,C)
    threshold = 1+isqrt(isqrt(uniform.numerator*10**12//uniform.denominator))
    print("T, compact-sieve primes, split at u=1/j^2, j, log upper, Laplace bracket upper:",
          T,D,j,ell,up(C))
    print("k, sufficient 1000*h/sqrt(t) >=",prod(fixed),threshold,flush=True)
    ns = np.arange(lo+1+(c-lo-1)%21,lo+width+1,21,dtype=np.int64)
    for p in primerange(11,44):
        split = np.array([pow((-20*j-2)%p,(p-1)//2,p)==1 for j in range(p)])
        ns = ns[split[ns%p]]
    records = []
    nexact = nextra = 0
    for nn in ns:
        n = int(nn)
        t = 20*n+2
        fac = factorint(t//2)
        if max(fac.values()) != 1:
            continue
        cnt = rho(t)
        hl = int(cnt[1:isqrt(t)+1].sum())
        hu = int(cnt[1:isqrt(4*t//3)+1].sum())
        extra = sorted(set(fac)-set(fixed))
        v,k = min((bound(t,ps,C),prod(ps)) for mask in range(1<<len(extra))
                  for ps in [fixed+[p for i,p in enumerate(extra) if mask>>i & 1]])
        score = Q(hl**4,t*t)/v
        if score<=1 and Q(hu**4,t*t)>v:
            h = class_number(t,cnt)
            assert hl <= h <= hu
            nexact += 1
            nextra += int(Q(h**4,t*t)>v)
        records.append((score,n,t,hl,hu,k,v))
    nhit = sum(r[0]>1 for r in records)
    print("interval, n mod 21, squarefree tested, excluded by h_lower,"
          " ambiguous brackets exactly evaluated, extra exclusions, total exclusions:",
          (lo,lo+width),c,len(records),nhit,nexact,nextra,nhit+nextra,flush=True)
    _,n,t,hl,hu,k,v = max(records)
    H = class_number(t,rho(t))
    print("strongest certificate (n,t,h_lower,h,h_upper,k,h_lower^4/t^2,miss ceiling):",
          n,t,hl,H,hu,k,Q(hl**4,t*t),up(v))
```
