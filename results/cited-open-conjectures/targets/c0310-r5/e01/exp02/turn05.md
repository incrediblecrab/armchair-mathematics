```python
from math import factorial
from time import monotonic
import numpy as np
from sympy import isprime

start = monotonic()

def batch_inverse(x, p):
    levels = [x]
    while len(x) > 1:
        x = x[::2]*x[1::2] % p
        levels.append(x)
    if not x[0]:
        return None
    y = np.array([pow(int(x[0]), -1, p)], dtype=np.int64)
    for x in levels[-2::-1]:
        z = np.empty_like(x)
        z[::2], z[1::2] = y*x[1::2] % p, y*x[::2] % p
        y = z
    return y

def powers(x, p, n):
    a = [1]
    for _ in range(1, n):
        a.append(a[-1]*x % p)
    return np.array(a, dtype=np.int64)

def bareiss(a):
    prev = 1
    for i in range(len(a)-1):
        pivot = a[i][i]
        assert pivot
        for j in range(i+1, len(a)):
            for k in range(i+1, len(a)):
                a[j][k], rem = divmod(pivot*a[j][k]-a[j][i]*a[i][k], prev)
                assert not rem
        prev = pivot
    return a[-1][-1]

def scan(r, s):
    pairs = [(p,q) for q in range(2,r+1) for p in range(1,q)]
    degrees = [r*(s+r+1)-p-q for p,q in pairs]
    widths = [d//2+1 for d in degrees]
    N = 1 << max(degrees).bit_length()
    rev = np.array([int(f"{j:0{N.bit_length()-1}b}"[::-1],2) for j in range(N)])
    ix = np.concatenate([j*N+np.arange(w) for j,w in enumerate(widths)])
    bound = factorial(r)*(s+2*r+1)**max(degrees)
    acc = np.zeros(len(ix), dtype=object)

    # For larger shifts, form the relatively few input polynomials just once.
    nmax = s+2*r+1
    moments = np.zeros((2*r+2,nmax+1),dtype=object)
    for n in range(s,nmax+1):
        b = [1]
        for h in range(1,n+1):
            b = [h*x+(n+1-h)*y for x,y in zip(b+[0],[0]+b)]
        moments[n-s,:n+1] = b

    def transform(a, twiddles, prime):
        a = np.ascontiguousarray(a[:,rev])
        for v in twiddles:
            h = len(v)
            blocks = a.reshape(a.shape[0],-1,2*h)
            x = blocks[:,:,:h].copy()
            y = blocks[:,:,h:]*v % prime
            blocks[:,:,:h], blocks[:,:,h:] = (x+y) % prime, (x-y) % prime
        return a

    def all_cofactors(S, prime):
        det = np.ones(N,dtype=np.int64)
        C = np.ones((1,N),dtype=np.int64)
        old_inv = old_ratio = 0
        for j in range(r+1):
            h = S[0]
            inv = batch_inverse(h,prime)
            if inv is None:
                return None
            ratio = S[1]*inv % prime
            alpha, beta = (ratio-old_ratio) % prime, h*old_inv % prime
            T = np.empty((j+2,N),dtype=np.int64)
            T[0], T[1:] = 0, C
            T[:-1] -= alpha*C
            if j:
                T[:-2] -= beta*oldC
            T %= prime
            if j == r:
                break
            nxt = S[2:]-alpha*S[1:-1]
            if j:
                nxt -= beta*oldS[2:len(S)]
            oldS,S = S,nxt % prime
            oldC,C = C,T
            old_inv,old_ratio = inv,ratio
            det = det*h % prime

        # det times the Christoffel-Darboux kernel gives the adjugate.
        vals = np.empty((len(pairs),N),dtype=np.int64)
        upper = np.zeros_like(C)
        for q in range(r,1,-1):
            cur = T[q+1]*C[:q]
            if q < r:
                cur -= C[q+1]*T[:q]
            cur[1:] += upper[:q-1]
            cur %= prime
            sign = 1-2*((q+np.arange(1,q)) % 2)
            vals[(q-1)*(q-2)//2:q*(q-1)//2] = sign[:,None]*det*cur[1:] % prime
            upper = cur
        return vals

    modulus, pi, count = 1, (1<<26)//N, 0
    while modulus <= 2*bound:
        if monotonic()-start > 244:
            print("unfinished (r,s) excluded:", (r,s), flush=True)
            return None
        pi += 1
        prime = pi*N+1
        if not isprime(prime):
            continue
        assert 4*prime**2 < 2**63
        g = 2
        while pow(pow(g,(prime-1)//N,prime),N//2,prime) == 1:
            g += 1
        roots = powers(pow(g,(prime-1)//N,prime),prime,N)
        idx = [np.arange(h)*(N//(2*h)) for h in (1<<i for i in range(N.bit_length()-1))]
        fw, bw = [roots[j] for j in idx], [roots[-j] for j in idx]
        reduced = (moments % prime).astype(np.int64)
        for c in range(2,32):
            a = np.zeros((len(moments),N),dtype=np.int64)
            a[:,:nmax+1] = reduced*powers(c,prime,nmax+1) % prime
            vals = all_cofactors(transform(a,fw,prime),prime)
            if vals is not None:
                break
        else:
            continue
        scales = powers(pow(c,-1,prime),prime,N)*pow(N,-1,prime) % prime
        a = transform(vals,bw,prime)*scales % prime
        if not count:
            for v,d in zip(a,degrees):
                assert not np.any(v[d+1:]) and np.array_equal(v[:d+1],v[d::-1])
        v = a.ravel()[ix]
        delta = (v-(acc % prime).astype(np.int64))*pow(modulus,-1,prime) % prime
        acc += modulus*delta.astype(object)
        modulus *= prime
        count += 1

    acc[acc > modulus//2] -= modulus
    offset = zeros = nonrising = 0
    for (p,q),d,width in zip(pairs,degrees,widths):
        v = acc[offset:offset+width].tolist()
        offset += width
        if min(v) < 0:
            k = next(i for i,x in enumerate(v) if x < 0)
            print("NEGATIVE (L,s,P,Q,k,coefficient):", (r,s,(p,),(q,),k,v[k]), flush=True)
            return None
        zeros += 2*v.count(0)-int(d%2 == 0 and v[-1] == 0)
        nonrising += any(y <= x for x,y in zip(v,v[1:]))
        if (p,q) in {(r//3,2*r//3),(r-2,r)}:
            I = [i for i in range(r+1) if i != p]
            J = [s+j for j in range(r+1) if j != q]
            # At t=2, m_n=(2n+1)!/(n+1)!; compare to the direct minor.
            expected = bareiss([[factorial(2*(i+j)+1)//factorial(i+j+1) for j in J] for i in I])
            value = 0
            for x in v+(v[::-1] if d%2 else v[-2::-1]):
                value = 2*value+x
            assert value == expected

    out = (len(pairs),sum(d+1 for d in degrees),zeros,nonrising)
    print("r,s,minors,full coefficients,zeros,non-strictly-rising lower halves,seconds:",
          (r,s,*out,round(monotonic()-start,1)), flush=True)
    return out

totals = [0]*4
for r,s in [(4,256),(8,96),(12,64),(16,32),(20,12),(24,1),
            (6,512),(8,256),(12,128),(20,32),(24,12),(16,96),(28,8)]:
    result = scan(r,s)
    if result is None:
        break
    totals = [x+y for x,y in zip(totals,result)]
print("certified shifted totals (minors,coefficients,zeros,nonrising):", totals)
```
