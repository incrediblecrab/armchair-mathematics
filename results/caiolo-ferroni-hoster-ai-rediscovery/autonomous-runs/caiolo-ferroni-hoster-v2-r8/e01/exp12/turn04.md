```python
from math import comb, factorial
from time import monotonic
import numpy as np
import sympy as s

# Reconstruct the entire parameter discriminant with certified integer CRT.
# t=1/q; P_r=q^(-binom(r,2))*H*_r. Group Theorem 4.1 by penultimate flat:
# P_r=1+sum_j [r j]_t P_j (x+...+x^(r-j-1)).
def gamma_rows(R):
    width = (factorial(R).bit_length()+7)//8
    B = 1 << (8*width)
    H, row = [[1]], [1]
    for r in range(1,R+1):
        row = [1]+[row[j-1]+B**j*row[j] for j in range(1,r)]+[1]
        h = [1]+[0]*(r-1)
        for j in range(r-1):
            for i,c in enumerate(H[j]):
                v = row[j]*c
                for d in range(1,r-j):
                    h[i+d] += v
        H.append(h)
        # Nonnegative t-coefficients; at t=x=1 their total is r!, so no carries.
        D = comb(r,2)
        def unpack(a):
            b = a.to_bytes(width*(D+1),"little")
            return [int.from_bytes(b[i:i+width],"little") for i in range(0,len(b),width)]
        h = [unpack(a) for a in h]
        assert h == h[::-1] and sum(map(sum,h)) == factorial(r)
        g = []
        for k in range((r-1)//2+1):
            a = h[k][:]
            for i,b in enumerate(g):
                v = comb(r-1-2*i,k-i)
                for j,c in enumerate(b):
                    a[i+j] -= v*c
            assert not any(a[:k]) and a[k] == comb(r-1-k,k) and min(a) >= 0
            while not a[-1]:
                a.pop()
            g.append(a[k:])  # normalized Gamma_r(q*z)
        yield r,g

def powers(x,n,p):
    a = [1]*n
    for i in range(1,n):
        a[i] = a[i-1]*x % p
    return np.array(a,dtype=np.int64)

def ntt(a,w,p,rev):
    n = len(rev)
    a = np.ascontiguousarray(a[...,rev])
    tw = powers(w,n//2,p)
    k = 2
    while k <= n:
        b = a.reshape(-1,n//k,k)
        h = k//2
        u = b[:,:,:h].copy()
        v = (b[:,:,h:]*tw[::n//k]) % p
        b[:,:,:h], b[:,:,h:] = (u+v)%p, (u-v)%p
        k *= 2
    return a

def inverse_vector(v,p):
    layers = []
    while len(v)>1:
        layers.append(v)
        v = v[::2]*v[1::2]%p
    u = np.array([pow(int(v[0]),-1,p)],dtype=np.int64)
    for v in layers[::-1]:
        a = np.empty_like(v)
        a[::2],a[1::2] = u*v[1::2]%p,u*v[::2]%p
        u = a
    return u

def disc_mod(g,p,w,rev,scale):
    n,m = len(rev),len(g)-1
    a = np.zeros((m+1,n),dtype=np.int64)
    for i,coeff in enumerate(g):
        a[m-i,:len(coeff)] = [c%p for c in coeff]
    a = ntt(a*powers(scale,n,p)%p,w,p,rev)
    # Reverse in z to make the polynomial monic. This preserves discriminant.
    b = a[1:]*np.arange(1,m+1,dtype=np.int64)[:,None]%p
    res = np.ones(n,dtype=np.int64)
    while len(b)>1:
        u = b[-1]
        if np.any(u==0):
            return None  # discard this evaluation grid; do not assume generic degrees
        inv = inverse_vector(u,p)
        v1 = a[-1]*inv%p
        v0 = ((a[-2]-v1*b[-2])%p)*inv%p
        rem = (a[:-2]-v0*b[:-1])%p
        rem[1:] = (rem[1:]-v1*b[:-2])%p
        res = res*(u*u%p)%p
        a,b = b,rem
    res = res*b[0]%p
    if m*(m-1)//2%2:
        res = -res
    coef = ntt(res,pow(w,-1,p),p,rev)*pow(n,-1,p)%p
    return coef*powers(pow(scale,-1,p),n,p)%p

def discriminant(g):
    m = len(g)-1
    D = max(map(len,g))-1
    # Sylvester determinant of the reversed monic polynomial and its derivative:
    # product of row l1 norms bounds the coefficient l1 norm of its determinant.
    S = sum(map(sum,g))
    bound = S**(2*m-1)*m**m
    deg_bound = (2*m-1)*D
    n = 1 << deg_bound.bit_length()
    rev = np.array([int(f"{i:0{n.bit_length()-1}b}"[::-1],2) for i in range(n)])
    crt,M,np_used = [0]*(deg_bound+1),1,0
    p = (1<<30)+1
    while M <= 2*bound:
        p -= n
        if not s.isprime(p):
            continue
        c = 2
        while True:
            w = pow(c,(p-1)//n,p)
            if pow(w,n//2,p) != 1:
                break
            c += 1
        for scale in (3,5,7,11,13):
            v = disc_mod(g,p,w,rev,scale)
            if v is not None:
                break
        if v is None:
            continue
        assert not np.any(v[deg_bound+1:])
        inv = pow(M,-1,p)
        crt = [a + M*((int(b)-a)*inv % p) for a,b in zip(crt,v)]
        M *= p
        np_used += 1
    crt = [a if 2*a <= M else a-M for a in crt]
    while not crt[-1]:
        crt.pop()
    assert sum(map(abs,crt)) <= bound
    return crt,np_used

def check():
    start = monotonic()
    z = s.Symbol("z")
    for r,g in gamma_rows(30):
        if r not in (5,11) and r<12:
            continue
        d,used = discriminant(g)
        for t in (0,1,2):
            def ev(a):
                v = 0
                for c in a[::-1]:
                    v = v*t+c
                return v
            f = s.Poly.from_list([ev(a) for a in g[::-1]],z,domain=s.ZZ)
            assert ev(d) == f.discriminant()
        if r == 5:
            assert d == [5,22,43,64,75,74,61,40,24,8,4]
        if min(d) >= 0 and d[0] > 0:
            interval = "all t>=0"
        else:
            # Backward interval Horner lower bound on 0<=t<=1/2.
            lo,den = 0,1
            for c in reversed(d):
                den *= 2
                lo = c*den+min(0,lo)
            interval = "[0,1/2]" if lo>0 else "inconclusive"
        print("r",r,"lead degree",len(g[-1])-1,"disc degree",len(d)-1,
              "negative disc coefficients",sum(c<0 for c in d),
              "disc(0)",d[0],"CRT primes",used,"positive on",interval,
              "elapsed",round(monotonic()-start,1),flush=True)
        if interval == "inconclusive" or monotonic()-start > 185:
            break

check()
```
