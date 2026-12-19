```python
from math import gcd
from fractions import Fraction
from sympy import primerange

# Target larger denominators without factoring exponentially large orbit terms.
# For seed (6,1), n=2j+3, let L_n be the Pell number (L_0,L_1)=(0,1).
# Then u=L_(n+1)/2, v=L_(n-1)/2, u-v=L_n, p=u+v, h=1.
# Sample all odd 13-smooth n in [3,10^18], extracting the full part of q
# supported on primes <=997. No assertion about larger prime factors.
def pell(n, mod=None):
    a,b=0,1
    for bit in bin(n)[2:]:
        c,d=2*a*(b-a),a*a+b*b
        if bit=="1":
            c,d=d,2*d+c
        if mod is not None:
            c,d=c%mod,d%mod
        a,b=c,d
    return a,b

def val(x,l):
    assert x>0
    e=0
    while x%l==0:
        x//=l
        e+=1
    return e

primes=list(map(int,primerange(3,998)))
ranks=[]
for l in primes:
    a,b=1,2
    r=1
    while a%l:
        a,b=b%l,(2*b+a)%l
        r+=1
    s=val(pell(r)[0],l)
    assert r>2 and s>0
    ranks.append((l,r,s))

# For odd l of rank r, v_l(L_(r*t))=v_l(L_r)+v_l(t).
# Indeed (1+sqrt(2))^r=A+B sqrt(2), l|B, l does not divide A.
# Binomial expansion preserves v_l(B) on powering by a unit mod l,
# and increases it by exactly one on powering by l.
def extract(n):
    q=1 << ((2+val(n-1,2)+val(n+1,2))//4)
    for l,r,s in ranks:
        rem=n%r
        if not rem:
            q *= l**((s+val(n//r,l))//2)
        elif rem==1:
            q *= l**((s+val((n-1)//r,l))//4)
        elif rem==r-1:
            q *= l**((s+val((n+1)//r,l))//4)
    return q

def direct(n):
    a,b=pell(n)
    u,v=b//2,(b-2*a)//2
    p=u+v
    T=16*u*v*(u-v)**2
    assert u-v==a and T==p**4-1 and gcd(p,T)==1
    return p,T

for n in range(3,402,2):
    p,T=direct(n)
    q=extract(n)
    assert T%q**4==0 and all((T//q**4)%l**4 for l in [2]+primes)

ns=[1]
for l in (3,5,7,11,13):
    new=[]
    for base in ns:
        z=base*l
        while z<=10**18:
            new.append(z)
            z*=l
    ns.extend(new)
ns.sort()
best=None
hits=[]
largest=(0,0)
for n in ns[1:]:
    q=extract(n)
    if q>largest[0]:
        largest=(q,n)
    if q>10**7:
        hits.append((n,q))
    if n<128:
        p,T=direct(n)
        k=T//q**4
        R=Fraction(q**9,p**3*T)
        if best is None or R>best[0]:
            best=(R,n,p,q,k)

# p>2^(n-1), T>p^4/2. For all these q, k is nonsquare since
# (p^2-1)^2<T<p^4. Also q<p and 2q<p^3 certify convergence.
Q=largest[0]
assert 2*Q**9*best[0].denominator < (1<<(7*127))*best[0].numerator
print("seed (6,1), odd 13-smooth indices n=2j+3; visits, largest n, q>10^7:",
      len(ns)-1,ns[-1],len(hits))
print("best (R,n,p,q,k):",best)
print("largest (q,n):",largest,"first two >10^7 (n,q):",hits[:2])

def certify(n,q):
    # Independently certify the exact supported extraction at the reported indices.
    for l in [2]+primes:
        e=val(q,l)
        m=l**(4*(e+1))
        a,b=pell(n,m)
        Tmod=4*(b-2*a)*b*a*a % m
        assert Tmod!=0 and Tmod%l**(4*e)==0
    E=7*(n-1)-(2*q**9).bit_length()
    print("n,j,q; R<2^-E:",n,(n-3)//2,q,E)

certify(largest[1],Q)
if hits:
    n,q=hits[0]
    certify(n,q)
    # For larger odd n', p(n')>2^(n'-n)*p(n) by the two-step recurrence.
    if len(hits)>1:
        assert (2*Q**9).bit_length() <= 7*(hits[1][0]-n)
    print("first large-q hit also maximizes R among the large-q hits")
```
