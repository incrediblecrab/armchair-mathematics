```python
from fractions import Fraction as F
from math import gcd, isqrt

def cf(u, v):
    h, p, j, q = 0, 1, 1, 0
    while v:
        t, w = divmod(u, v)
        u, v = v, w
        h, p, j, q = p, t*p+h, q, t*q+j
        yield p, q

def through(k, cap):
    bits = 64
    while True:
        t = 1 << bits
        lo = isqrt(isqrt(k*t**4))
        assert lo**4 < k*t**4 < (lo+1)**4
        rows = []
        for x,y in zip(cf(lo,t), cf(lo+1,t)):
            if x != y:
                break
            if x[1] > cap:
                return rows, x
            rows.append(x)
        bits *= 2

def scores(k,p,q):
    d = p**4-k*q**4
    M,C = sorted((p**4,k*q**4))
    P = abs(d)*p*k*q
    return d,M,C,P,F(M*M,P**3),F(C*C,P**3)

# A hit even under the larger-numerator reading forces the same error bound:
# D < C^(2/3)/(pkq), hence D/C < 1/5, and (5/4)^3 < k.
assert F(5,4)**3 < 5
for r in (3,5,7,9,11,13):
    B = r**4
    k,A,E = (B-1)//16,32*(B+1),(B-1)//2
    T = F(r,2*(B-1))
    cutoff = A**12*T**13/k**6 if r==3 else A**6*T**6/k**3
    cap = (cutoff.numerator-1)//cutoff.denominator
    rows,nxt = through(k,cap)
    tested = [(p,q,*scores(k,p,q)[-2:]) for p,q in rows if p*q>1 and gcd(p,k)==1]
    assert all(R <= S < 1 for p,q,R,S in tested)
    print("r,cap,next_q,count,max(M^2/P^3),max(C^2/P^3):",
          r,cap,nxt[1],len(tested),max(x[2] for x in tested),max(x[3] for x in tested))
    if r==9:
        p = r*(8*B-5)//3
        q = 2*(8*B-3)//3
        assert (p,q) in rows and gcd(p,k)==gcd(p,q)==1
        d,M,C,P,R,S = scores(k,p,q)
        d0,M0,C0,P0,R0,S0 = scores(k,r,2)
        assert C0 < P0 and P < M and S < 1
        print("r=9 seed (p,q,d,M,C,P):",r,2,d0,M0,C0,P0)
        print("r=9 later (p,q,d,M,C,P):",p,q,d,M,C,P)
        print("Certified CF prefix to later pair:",rows[:rows.index((p,q))+1])

# Monotone form of the all-denominator threshold, checked at its transition.
for r in (13,15):
    B = r**4
    k,A,T = (B-1)//16,32*(B+1),F(r,2*(B-1))
    ratio = A**6*T**7/k**3
    assert ratio == F(2**35,r**9)*(1+F(1,B))**6/(1-F(1,B))**10
    print("threshold at r",r,": floor(1000 * cubed threshold ratio) =",1000*ratio//1)
```
