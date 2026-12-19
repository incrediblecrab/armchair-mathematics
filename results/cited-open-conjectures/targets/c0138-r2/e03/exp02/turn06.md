```python
from math import isqrt
import numpy as np
from sympy import integer_nthroot

# Extend the uv search using the completed negative-Pell exclusion.
# Write z=ab=uv, 3<=a<b, and h=(p^2+1)/w^4. A hit satisfies
# h^9 p^10 < 4 z^36. In particular p<z^4 and, for z<=10^9,
# p<10^36. Turn 4 therefore forces h>=32,000,001 whenever w>10^7;
# turn 2 already excluded w<=10^7.
Z = 10**9
H = 32_000_001
H9 = H**9
A = isqrt(Z)

# For p=t*b^4 +/- 1, t>=1 and p >= (80/81)*t*b^4.
# Since 4*(81/80)^10 < 5, a hit needs t^10*b^4*H^9 < 5*a^36.
# For this Z, the resulting bound on t is below a^2. Recover t modulo
# a^2 first, then test the full congruence only for those small t.
assert 4*81**10 < 5*80**10
phi = list(range(A+1))
for l in range(2,A+1):
    if phi[l] == l:
        for i in range(l,A+1,l):
            phi[i] -= phi[i]//l

def inv4_table(a):
    x = np.arange(a,dtype=np.int64)
    r = np.ones(a,dtype=np.int64)
    e = (-4) % phi[a]
    y = x
    while e:
        if e & 1:
            r = (r*y) % a
        e >>= 1
        if e:
            y = (y*y) % a
    y = (x*x) % a
    r[(r*((y*y) % a)) % a != 1] = 0
    return r

scanned = small_t = full_crt = survive = 0
pending = []
max_hcap = (0,)
for a in range(3,A+1,2):
    if a in (1001,5001,10001,20001,30001):
        print("through a =", a-2, "scanned, small t, CRT, pending:",
              scanned, small_t, full_crt, survive, flush=True)
    lo = a+2
    a2 = a*a
    a4 = a2*a2
    c = 5*a**36 // H9
    hi = min(Z//a, isqrt(isqrt(c)))
    if hi < lo:
        continue
    T = int(integer_nthroot(c//lo**4,10)[0])
    assert 0 < T < a2
    inv = inv4_table(a)
    for start in range(lo,hi+1,262144):
        bs = np.arange(start,min(start+262144,hi+1),2,dtype=np.int64)
        scanned += len(bs)
        # C=b^4 mod a^2. C, C^2 after reduction, and C*t0 fit int64.
        C = (bs % a2)**2 % a2
        C = (C*C) % a2
        I = inv[bs % a]
        t0 = (2*I) % a
        tplus = t0 + a*((-((C*t0-2)//a)*I) % a)
        tt = int(integer_nthroot(c//start**4,10)[0])
        for idx in np.flatnonzero((tplus != 0) & (np.minimum(tplus,a2-tplus) <= tt)):
            b = int(bs[idx])
            r = int(tplus[idx])
            B = b**4
            for t,sgn in ((r,-1),(a2-r,1)):
                if t > tt:
                    continue
                small_t += 1
                if t**10*B > c or (t*B+2*sgn) % a4:
                    continue
                full_crt += 1
                p = t*B+sgn
                u,v = (a,b) if sgn==-1 else (b,a)
                assert (p-1) % u**4 == (p+1) % v**4 == 0
                z = a*b
                n = p*p+1
                num = z**36*n**5
                den = p**12*(n-2)**4
                hcap = int(integer_nthroot((num-1)//den,9)[0])
                max_hcap = max(max_hcap,(hcap,p,u,v))
                if hcap >= H:
                    survive += 1
                    pending.append((p,u,v,hcap))

print("z cap",Z,"odd pairs after b bound",scanned,"oriented small t",small_t,
      "full CRT with coarse bound",full_crt,"largest (hcap,p,u,v)",max_hcap)
print("remaining exact cofactor tests (p,u,v,hcap):",pending)
if not pending:
    print("Both w>400000000 and uv>1000000000 required; q exclusion through",400000000*Z)
```
