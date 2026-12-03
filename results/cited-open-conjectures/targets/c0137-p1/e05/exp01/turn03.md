```python
from fractions import Fraction as Q
from itertools import product
from math import gcd, comb, isqrt
from collections import Counter
import mpmath as mp
import numpy as np
import sympy as s

# Test whether one conjugate excludes a sextic for *all* index pairs,
# without the 100000 cutoff: certify Re(Phi_n(z)) > 0 for every n >= 2.
x = s.Symbol("x")
L = Q(71, 100)
U = 1/L**2
assert L/(1-L**2) + Q(100,357)*L**3/(1-L**6) < Q(157,100)

def inside(f,r):
    a,b = r.numerator,r.denominator
    h = [v*a**(6-i)*b**i for i,v in enumerate(f)]
    while len(h)>1:
        A,B = h[0],h[-1]
        if abs(B)>=abs(A):
            return False
        t = [A*h[i]-B*h[-1-i] for i in range(len(h)-1)]
        k = gcd(*t)
        h = [v//k for v in t]
    return True

def catalog():
    V = [(v,w,1/(v*w)) for v,w in product((L,U),repeat=2)
         if L<=1/(v*w)<=U]
    A,B,C,E,D,H = [int(max(2*sum(t**k for t in vs) for vs in V))
                    for k in (1,2,3,-1,-2,-3)]
    for a,e in product(range(-A,A+1),range(-E,E+1)):
        for b in range((a*a-B+1)//2,(a*a+B)//2+1):
            for d in range((e*e-D+1)//2,(e*e+D)//2+1):
                if (a,b)==(e,d):
                    continue
                v,w = -a**3+3*a*b,-e**3+3*e*d
                for c in range(max((v-C+2)//3,(w-H+2)//3),
                               min((v+C)//3,(w+H)//3)+1):
                    f=(1,a,b,c,d,e,1)
                    neg=(1,-a,b,-c,d,-e,1)
                    if f>neg or 2+b+d<=abs(a+c+e):
                        continue
                    if inside(f,U) and inside(f[::-1],1/L):
                        P=s.Poly.from_list(f,x,domain=s.ZZ)
                        if P.count_roots(-s.oo,s.oo)==0 and P.is_irreducible:
                            yield f,1+(f!=neg)

T=1<<50
K=384
mp.mp.dps=65
def mul(z,w):
    a,b=z
    c,d=w
    return a*c-b*d,a*d+b*c

def centres(f):
    for approx in sorted(np.roots(f),key=abs):
        if approx.imag<=0 or abs(approx)>.965:
            continue
        z=mp.mpc(approx.real,approx.imag)
        df=[(6-i)*v for i,v in enumerate(f[:-1])]
        for _ in range(5):
            z-=mp.polyval(f,z)/mp.polyval(df,z)
        C=(int(mp.nint(T*z.real)),int(mp.nint(T*z.imag)))
        cp=[(1,0)]
        for _ in range(6):
            cp.append(mul(cp[-1],C))
        # Integer coefficients of T^6 F((C+w)/T).
        coeff=[]
        for j in range(7):
            v=[f[6-i]*comb(i,j)*T**(6-i) for i in range(j,7)]
            coeff.append(tuple(sum(t*cp[i][l] for i,t in enumerate(v))
                               for l in (0,1)))
        # Rouche on |w|=4, with l1 upper and linfinity lower norm.
        assert sum(4**j*(abs(a)+abs(b)) for j,(a,b) in enumerate(coeff)
                   if j!=1) < 4*max(map(abs,coeff[1]))
        r=Q((1000*(isqrt(C[0]**2+C[1]**2)+5)+T-1)//T,1000)
        if r<1:
            yield C,r

small=(3,5,7,11,13,17)
large=list(map(int,s.primerange(19,K+1)))
assert 19*23>K
divsets=[[(1,1)]]
for p in small:
    divsets += [ds+[(d*p,-v) for d,v in ds if d*p<=K] for ds in divsets]

def certify(C,r):
    powers=[(T,0)]
    for _ in range(K):
        a,b=mul(powers[-1],C)
        powers.append((a//T,b//T))
    # |T*z^j - powers[j]| <= (4+sqrt(2))*j < 6*j.
    # For log(1-sigma*z^d), keep Taylor terms of total exponent <= K.
    # Summed over all participating d, rounding error is < 7*K^3/T;
    # the omitted terms have total modulus <= sum_{j>K} j*r^j.
    tail=r**(K+1)*((K+1)-K*r)/(1-r)**2
    error=7*K**3+(T*tail.numerator+tail.denominator-1)//tail.denominator
    im=[b for a,b in powers]
    logs={sign:[0]+[-sum(((sign if j%2 else 1)*im[t*j])//j
                         for j in range(1,K//t+1)) for t in range(1,K+1)]
          for sign in (-1,1)}
    h=1
    while r**h>L:
        for sign in (-1,1):
            v=logs[sign]
            for ds in divsets:
                # Up to an overall sign, log Phi_n is a sum of
                # mu(d)*log(1-sign*z^(hd)) over odd divisors of a
                # squarefree core. This also covers core 2 (1+z^h).
                base=sum(u*v[h*d] for d,u in ds if h*d<=K)
                lo=hi=base
                for p in large:
                    if h*p>K:
                        break
                    # There is at most one prime >17 per squarefree d<=K.
                    # Its entire contribution is either this delta or zero.
                    delta=-sum(u*v[h*p*d] for d,u in ds if h*p*d<=K)
                    lo+=min(0,delta)
                    hi+=max(0,delta)
                if (max(-lo,hi)+error)*100000 >= 157079*T:
                    return False
        h+=1
    # For larger h the certified radius-71/100 argument bound applies.
    return True

F=list(catalog())
assert sum(w for _,w in F)==550
stats=Counter()
remaining=[]
for f,w in F:
    for j,(C,r) in enumerate(centres(f),1):
        if certify(C,r):
            stats[j]+=w
            break
    else:
        remaining.append((f,w))
print("All-index exclusions by conjugate number:",dict(stats))
print("Sextics unresolved by uniform positive real part:",sum(w for _,w in remaining))
print("Unresolved representatives under x -> -x (first 25):",remaining[:25])
```
