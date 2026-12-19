```python
from array import array
from fractions import Fraction
from math import isqrt, prod
from sympy import factorint, isprime, primerange, sqrt_mod
from sympy.ntheory.modular import crt

def target(Y):
    Q = [q for q in primerange(3, Y+1) if q % 4 == 3]
    a, M = map(int, crt([40]+Q, [31]+[(q+1)//2 for q in Q]))
    lo = max(Y, 10_000_001)
    p = a + ((lo-a)//M+1)*M
    while not isprime(p):
        p += M
    assert p < 2**64 and all(2*p % q == 1 for q in Q)
    return p, Q

def first_witness(t):
    for w in range(isqrt(t)//5+1):
        m = t-25*w*w
        F = {int(q): int(e) for q,e in factorint(m).items()}
        assert prod(q**e for q,e in F.items()) == m and all(isprime(q) for q in F)
        if any(q % 4 == 3 and e % 2 for q,e in F.items()):
            continue
        u,v = 1,0
        for q,e in F.items():
            if q % 4 == 3:
                d = q**(e//2)
                u,v = u*d,v*d
                continue
            if q == 2:
                a,b = 1,1
            else:
                h,a = q,int(sqrt_mod(-1,q))
                while a*a > q:
                    h,a = a,h%a
                b = isqrt(q-a*a)
                assert a*a+b*b == q
            for _ in range(e):
                u,v = u*a-v*b,u*b+v*a
        if u % 2 == 0:
            u,v = v,u
        u = u if u % 5 == 1 else -u
        v = v if v % 5 == 1 else -v
        x,y,z = (u-1)//10,(v+5*w-1)//10,(v-5*w-1)//10
        n = x*(5*x+1)+y*(5*y+1)//2+z*(5*z+1)//2
        assert t == u*u+v*v+25*w*w == 20*n+2
        return w,(u,v),(x,y,z),F

def root(t,q):
    c = t % q
    assert c
    if q % 4 == 3:
        s = pow(c,(q+1)//4,q)
    elif q % 8 == 5:
        s = pow(c,(q+3)//8,q)
        if s*s % q == q-c:
            s = s*pow(2,(q-1)//4,q) % q
    else:
        if pow(c,(q-1)//2,q) != 1:
            return None
        s = int(sqrt_mod(c,q))
    return s*pow(5,-1,q)%q if s*s%q == c else None

def exhaustive(t,Q):
    N = isqrt(t)//5+1
    rem = array('Q', ((t-25*w*w) >> int(w%2==0) for w in range(N)))
    block = array('Q',[0])*N
    divsum = array('I',[1])*N

    def strike(q,r):
        for start in (r,q-r):
            for w in range(start,N,q):
                if block[w]:
                    continue
                v = rem[w]
                assert v % q == 0
                e,v = 1,v//q
                while v % q == 0:
                    e,v = e+1,v//q
                rem[w] = v
                if q % 4 == 3:
                    if e % 2:
                        block[w] = q
                else:
                    divsum[w] *= e+1

    for q in Q:
        strike(q,pow(5,-1,q))
    local = block.count(0)
    done = set(Q) | {2,5}
    for q in primerange(3,isqrt(t)+1):
        if q not in done:
            r = root(t,q)
            if r is not None:
                strike(q,r)

    good = rf = 0
    first = None
    for w in range(N):
        if block[w]:
            continue
        v = rem[w]
        # All prime factors <= floor(sqrt(t)) have been divided out.
        if v % 4 == 3:
            block[w] = v
            continue
        assert v % 4 == 1
        good += 1
        rf += 4*(1+(w!=0))*divsum[w]*(1+(v!=1))
        if first is None:
            first = w
    assert good == block.count(0) and rf % 16 == 0
    if not good:
        print("OMISSION", (t-2)//20, list(block), flush=True)
    return N,local,good,rf,first

for Y in (47,59,67,71):
    p,Q = target(Y)
    t = 2*p
    answer = first_witness(t)
    print("WITNESS", dict(Y=Y,p=p,n=(p-1)//10,least_w=answer[0],
          uv=answer[1],xyz=answer[2],residual_factors=answer[3]), flush=True)
    if Y <= 59:
        N,local,good,rf,first = exhaustive(t,Q)
        assert answer[0] == first
        print("EXACT", dict(Y=Y,interval_size=N,local_survivors=local,
              natural_density=str(prod(Fraction(q-1,q+1) for q in Q)),
              final_survivors=good,rf=rf), flush=True)
```
