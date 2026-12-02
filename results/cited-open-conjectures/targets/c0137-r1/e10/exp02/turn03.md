```python
from functools import cache
from math import gcd, prod
import sympy as s

# Bound the possible even cyclotomic orders for every q at each fixed p,
# not just q in the finite scan.
y, z = s.symbols("y z")
primes = (5, 7, 11, 13, 17, 19, 23, 29, 31)

def F_at(p, t):
    l = (p-1)//2
    U = sum(t**i for i in range(l+1))
    V = U-t**l
    return s.Poly.from_dict(
        {(i,): U*t**(i//2) if i%2 == 0 else -V*t**((i+1)//2)
         for i in range(p)}, z, domain=s.ZZ)

def order_bound(D):
    # phi(k)^2 >= k/2; bound k/phi(k) by the first primes' product.
    A = B = 1
    for l in s.primerange(2, 100):
        if A*l > 2*D*D:
            break
        A *= l
        B *= l-1
    return D*A//B

@cache
def at2(k):
    return ((1 << k)-1)//prod(at2(int(d)) for d in s.divisors(k)[:-1])

@cache
def cyclo(k):
    return s.Poly(s.cyclotomic_poly(k, y, polys=True), y, domain=s.ZZ)

def vanishes(p, q, k):
    # Cleared sparse even numerator. Its denominator (1-y^p)(1-y^q)
    # is nonzero at every root of even order k.
    a,b = (p+1)//2,(q+1)//2
    u,r = a+b-1,(p*q+1)//2
    c = [0]*k
    for i, t in ((0,1),(a,-1),(b,-1),(u,1)):
        c[i%k] += t
        c[(u+r-i)%k] += t
    return s.Poly.from_list(c[::-1], y, domain=s.ZZ).rem(cyclo(k)).is_zero

bound = order_bound(4*(max(primes)-1)**2)
orders = [(k,int(d)) for k,d in enumerate(s.sieve.totientrange(1,bound+1),1)
          if k%2 == 0]
for p in primes:
    # Put j=(q-1)/2, Z=Y^j, l=(p-1)/2, U=sum_{i=0}^l Y^i, V=U-Y^l.
    # Phi_p(Y)*E(Y)=F(Y,Z)=U(Y)U(Y Z^2)-YZ V(Y)V(Y Z^2).
    # If Y has order k divisible by 4, use its conjugate Y^(1+k/2);
    # if k=2 mod 4 use Y^(2+k/2). In either case Z gets sign (-1)^j.
    A = F_at(p,2)
    surviving_orders = set()
    hits = set()
    cert = []
    for e in (1,2):
        D = 2*e*(p-1)**2
        B = F_at(p,-2**e)
        for sign in (-1,1):
            C = s.Poly.from_dict({(e*i,): v*sign**i for (i,),v in B.terms()},
                                 z,domain=s.ZZ)
            R = abs(int(A.resultant(C)))
            assert R != 0
            ks = [k for k,d in orders if d <= D and k <= order_bound(D)
                  and k%4 == (0 if e == 1 else 2) and R%at2(k) == 0]
            cert.append((e,sign,R.bit_length(),ks))
            for k in ks:
                surviving_orders.add(k)
                for j in range((1-sign)//2,k,2):
                    q = 2*j+1
                    if not vanishes(p,q,k):
                        continue
                    if gcd(q,2*k) == 1:
                        hits.add((k,q,2*k,"class"))
                    else:
                        h = gcd(q,2*k)
                        if h > p and s.isprime(h) and h%(2*k) == q:
                            hits.add((k,h,0,"singleton"))
    print("p",p,"resultant certificates (e,sign,bits,possible even orders)",cert,
          "actual (order,q residue,modulus,type)",sorted(hits),flush=True)
```
