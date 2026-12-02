```python
from decimal import Decimal, localcontext
from math import gcd, isqrt, prod
from sympy import sieve, isprime

A = 5963006512550718759164254884728104465982384642510986707859139761391
M = 14187784967830709134353003053873250674066548007363693446520024201160
with localcontext() as ctx:
    ctx.prec = 920
    e = Decimal(2000).exp()
    lo = int(e.next_minus())
    assert lo == int(e.next_plus())
p = lo + 1 + (A-lo-1) % M + 24*M
t = 2*p
W = isqrt(t)//5

sieve.extend(5_000_000)
primes = list(map(int, sieve.primerange(2, 5_000_001)))
P = G = H = 1
for q in primes:
    if q > 200:
        break
    if q % 4 != 3:
        continue
    assert pow(t%q,(q-1)//2,q) == 1
    k, period = 1, q
    while period < 200**3:
        k += 1
        period *= q
    # Two distinct Hensel roots. Count only known even valuations below k
    # in the lower bound; allow either root modulo q^k in the upper bound.
    good = period - 2*period//q + sum(2*(q-1)*q**(k-j-1) for j in range(2,k,2))
    P *= period
    G *= good
    H *= good + 2
lb = (W//P)*G
ub = min(W,(W//P+1)*H)
print("Whole [1,W], all odd-valuation blockers q<=200: period bits =", P.bit_length())
print("Certified surviving fraction in parts per million:",
      lb*10**6//W, (ub*10**6 + W-1)//W, "; lower-bound digits =", len(str(lb)))

def corn(n):
    if n == 1:
        return (1,0)
    if n == 2:
        return (1,1)
    if n % 4 != 1:
        return None
    for a in range(2,100):
        b = pow(a,(n-1)//4,n)
        if b*b%n != n-1:
            continue
        x,y = n,min(b,n-b)
        while y*y > n:
            x,y = y,x%y
        z = isqrt(n-y*y)
        if y*y+z*z == n:
            return y,z
    return None

def mul(a,b):
    return a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0]

def extract(R, qs):
    fac = []
    for q in qs:
        k = 0
        while R%q == 0:
            R //= q
            k += 1
        if k:
            fac.append((q,k))
    return R,fac

cut = next(i for i,q in enumerate(primes) if q>50_000)
chunks = [(prod(s),s) for i in range(cut,len(primes),128) if (s:=primes[i:i+128])]
def small_extension(R):
    fac = []
    for block,qs in chunks:
        g = gcd(block,R)
        if g != 1:
            R,f = extract(R,[q for q in qs if g%q==0])
            fac.extend(f)
    return R,fac

unknown = []
hist = {}
witness = None
for w in range(1,931):
    m = t-25*w*w
    R,fac = extract(m,primes[:cut])
    if any(q%4==3 and k%2 for q,k in fac):
        tag = 'small blocker'
    elif R%4==3:
        tag = 'cofactor 3 mod 4'
    else:
        R,more = small_extension(R)
        fac.extend(more)
        if any(q%4==3 and k%2 for q,k in more):
            tag = 'extended blocker'
        else:
            assert R%4==1
            if isqrt(R)**2==R:
                U = (isqrt(R),0)
            elif isprime(R):
                U = corn(R)
            else:
                U = None
            if U is None:
                unknown.append((w,fac,R))
                tag = 'undecided'
            else:
                for q,k in fac:
                    if q%4==3:
                        U = mul(U,(q**(k//2),0))
                    else:
                        v = corn(q)
                        for _ in range(k):
                            U = mul(U,v)
                assert U[0]**2+U[1]**2+25*w*w == t
                witness = (w,fac,R.bit_length())
                break
    hist[tag] = hist.get(tag,0)+1
print("first constructed witness after extending trial factors:", witness)
print("status counts for all 1 <= w below witness:",hist)
print("unresolved w:",[u[0] for u in unknown])
print("earliest unresolved: (w, extracted factors, cofactor bits):",
      [(w,f,r.bit_length()) for w,f,r in unknown[:10]])
print("first 24 progression candidates, explicit compositeness certificates:")
first = p-24*M
for i in range(24):
    z = first+i*M
    q = next((q for q in primes[:cut] if z%q==0),None)
    assert q is not None or pow(2,z-1,z)!=1
    print(i, q if q is not None else "Fermat base 2", end="; ")
print(flush=True)
```
