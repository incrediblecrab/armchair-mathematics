```python
from fractions import Fraction
from math import gcd, isqrt, prod
from time import monotonic
import numpy as np
from sympy import integer_nthroot

# Close the high-k side for every q having ANY divisor t in [513,8191],
# not just q=t^2. One short root mod t^4 determines the actual p.
Q, K, Q0, T = 2**24, 2**23, 2**18, 3
start = monotonic()
def root(n, j):
    return int(integer_nthroot(n, j)[0])

D = root((T**5*Q**20-1)//K**8, 15)
# R>=1/3 implies d^3*p^8 < 6*q^12. Upper-bound the numerator in
# narrow d bands using exact integer roots at their lower endpoints.
caps = np.zeros(D+8193, dtype=np.int64)
i = 2
while i < len(caps):
    j = min(len(caps), i + max(1,i//64))
    caps[i:j] = root(6*Q**12//i**3,8)
    i = j
assert caps[2] < 513**4 and 24**5 < K

def sieve(n):
    f = bytearray(b"\1")*(n+1)
    f[:2] = bytes(2)
    for r in range(2,isqrt(n)+1):
        if f[r]:
            f[r*r::r] = bytes((n-r*r)//r+1)
    return f

prime = sieve(Q)
primorial = prod(r for r in range(2,Q//513+1) if prime[r])
ok = bytearray(b"\1")*(Q+1)
for r in (2,5):
    ok[0::r] = bytes(Q//r+1)
for r in range(11,Q+1,10):
    if prime[r]:
        ok[r::r] = bytes(Q//r)
del prime
covered = bytearray(Q+1)
prior = 0
hits = set()

def max_cofactor(n):
    # Every prime of q/t is <=Q/513. Recover the largest v supported on
    # these primes such that v^5 | n, without factoring the large n.
    g = gcd(n,primorial)
    v = 1
    layer = 0
    while g > 1:
        layer += 1
        if layer % 5 == 0:
            v *= g
        n //= g
        g = gcd(g,n)
    return v

for tl,th in [(513,1023),(1025,2047),(2049,4095),(4097,6143),(6145,8191)]:
    nt = units = short4 = lifts = large_cofactor = retained = 0
    for t in range(tl,th+1,2):
        if not ok[t]:
            continue
        nt += 1
        covered[t::t] = b"\1"*(Q//t)
        t2,t3,t4,m = t*t,t**3,t**4,t**5
        y,base,slope,curve,cubic,inv = np.zeros((6,t),dtype=np.int64)
        for x in range(1,t):
            if gcd(x,t)!=1:
                continue
            r = pow(x,5,t)
            assert not inv[r]
            y[r],base[r] = x,(x**5//t)%t3
            slope[r],curve[r],cubic[r] = 5*x**4%t3,10*x**3%t2,10*x*x%t
            inv[r] = pow(5*x**4,-1,t)
        unit = inv!=0
        n, tail = divmod(D+1,t)
        units += n*int(unit.sum()) + int(unit[:tail].sum()) - 1
        chunk = max(1,65536//t)
        for i in range(0,n+1,chunk):
            end = min(i+chunk,n+1)
            rows = np.arange(i,end,dtype=np.int64)[:,None]
            delta = rows-base
            h = (delta*inv)%t
            c = (delta-slope*h)//t - curve*h*h
            j = ((c%t)*inv)%t
            p3 = y+t*(h+t*j)
            cap = caps[i*t:end*t].reshape(-1,t)
            ii,rr = np.nonzero(unit & (p3<=cap) & (cap>24*Q0))
            if not len(ii):
                continue
            p = p3[ii,rr]
            d = (i+ii)*t+rr
            # If cap<t^3 then no fourth digit is needed: the actual p
            # would already equal p3. Otherwise lift to t^4 by Taylor.
            need = cap[ii,rr]>=t3
            if np.any(need):
                a,b = ii[need],rr[need]
                hh,jj = h[a,b],j[a,b]
                w = ((c[a,b]-slope[b]*jj)//t - 2*curve[b]*hh*jj
                     - cubic[b]*hh*hh*hh)
                p[need] += t3*(((w%t)*inv[b])%t)
            keep = (d>=2) & (d<=D) & (p>24*Q0) & (p<=cap[ii,rr])
            for x,z in zip(p[keep].tolist(),d[keep].tolist()):
                if gcd(x,z)!=1:
                    continue
                short4 += 1
                U = x**5-z
                if U%m:
                    continue
                lifts += 1
                v = max_cofactor(U//m)
                if v*t <= Q0:
                    continue
                large_cofactor += 1
                for a in range(Q0//t+1,min(v,Q//t)+1):
                    if v%a:
                        continue
                    q = a*t
                    if not ok[q]:
                        continue
                    k,rem = divmod(U,q**5)
                    assert rem==0
                    if k<=K or T*q**12 < (z*x)**3*U or integer_nthroot(k,5)[1]:
                        continue
                    P = z*x*k*q
                    R = Fraction(U**2,P**3)
                    assert R==Fraction(q**12,(z*x)**3*U) and gcd(x,k*q)==1
                    assert (2*x*q-1)**5 < k*(2*q*q)**5
                    retained += 1
                    row = (R,q,z,x,k,U,P,U*U,P**3)
                    hits.add(row)
                    print("R>=1/3 (R,q,d,p,k,M,P,M^2,P^3):",row,flush=True)
    mask = np.frombuffer(covered,dtype=np.uint8)[Q0+1:]
    valid = np.frombuffer(ok,dtype=np.uint8)[Q0+1:]
    total = int(np.count_nonzero(mask & valid))
    print("t band:",(tl,th),"[t,unit defects,short coprime p,t^5 lifts,"
          "large enough cofactor,R>=1/3]:",
          [nt,units,short4,lifts,large_cofactor,retained],
          "new and cumulative admissible q above 2^18:",total-prior,total,
          "seconds:",round(monotonic()-start,1),flush=True)
    prior = total

print("max d:",D,"all distinct retained:",sorted(hits,reverse=True),
      "strict hits:",sum(row[0]>1 for row in hits))
```
