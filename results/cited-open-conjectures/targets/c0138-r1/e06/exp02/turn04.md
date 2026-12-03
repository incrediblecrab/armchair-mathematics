```python
from math import gcd, isqrt
from fractions import Fraction
from time import monotonic
import numpy as np

START, END, SHIFT = 300_000_000, 3_000_000_000, 32
amax = isqrt(END)
mu = [1] * (amax + 1)
prime = bytearray(b"\1") * (amax + 1)
for p in range(2, amax + 1):
    if prime[p]:
        for d in range(p, amax + 1, p):
            prime[d] = 0
            mu[d] = -mu[d]
        for d in range(p*p, amax + 1, p*p):
            mu[d] = 0
divs = [[] for _ in range(amax+1)]
for d in range(1, amax+1, 2):
    if mu[d]:
        for a in range(d, amax+1, d):
            divs[a].append((d, mu[d]))

def iroot(x, n):
    l, r = 0, 1 << ((x.bit_length()+n-1)//n)
    while r-l > 1:
        t = (l+r)//2
        if t**n <= x:
            l = t
        else:
            r = t
    return l

def exact(m, a, b, q, A, B, count, best):
    C, J = abs(A), abs(B)
    swap = C < J
    D, n = (J, C) if swap else (C, J)
    prev, cur = D, n
    w0, z0, w, z = 0, 1, 1, 0
    dirs = [(0, 1, D)]
    while cur:
        dirs.append((w, z, cur))
        t, r = divmod(prev, cur)
        prev, cur = cur, r
        w0, w, z0, z = w, t*w+w0, z, t*z+z0
    for w, z, h in dirs:
        U, V = (z,w) if swap else (w,z)
        k = U*U + m*V*V
        if k < 2 or isqrt(k)**2 == k:
            continue
        top, bot = q**8, m**12*h**24*k**7
        if (top << (4*SHIFT)) <= bot:
            continue
        count[2] += 1
        count[3] += top > bot
        u = U if A > 0 else -U
        v = -V if B > 0 else V
        x = A*u-m*B*v
        p = isqrt(x)
        assert abs(A*v+B*u) == h and x*x+m*h*h == k*q**4
        data = (m,a,b,u,v,q,k,h,x,p)
        def record(key, n, d):
            old = best.get(key)
            if old is None or n*old[1] > d*old[0]:
                best[key] = (n,d,data)
        record("U^4",top,bot)
        if p*p != x:
            continue
        count[4] += 1
        if gcd(p,k*q) != 1:
            continue
        count[5] += 1
        defect = m*h*h
        P = defect*p*k*q
        num, den = p**5, (defect*k*q)**3
        assert p**8*den == num*P**3
        record("R",num,den)
        t = (-pow(p,-1,q)) % q
        r = (p*t+1)//q
        conv = k*(q+t)**4 < (p+r)**4
        count[6] += conv
        if num > den:
            assert conv
            count[7] += 1
            print("WIN", data, "P", P, "M^2-P^3", p**8-P**3, flush=True)

def scan(m, lo, hi, count, best):
    # U^4 = q^8/(m^12 h^24 k^7). If U > 2^-SHIFT then h<=H and w<=W.
    W = iroot(((hi**4) << (2*SHIFT))//m**6, 7)
    H = iroot(((hi**2) << SHIFT)//m**3, 6)
    T = lo**2//(2*W) - H
    assert T > H and hi**2 < 2**63
    base = np.arange(isqrt(hi//m)+1, dtype=np.int64)
    for a in range(1,isqrt(hi-m)+1,2 if m == 2 else 1):
        a2 = a*a
        l = isqrt(max(0,(lo-a2)//m)) + 1
        r = isqrt((hi-a2)//m)
        if m == 1:
            r = min(a,r)
            l += (l % 2 == a % 2)
        if l > r:
            continue
        # Möbius counts primitive inputs without a gcd on each vector element.
        if m == 1:
            odd = 1-a%2
            count[0] += sum(s*((r//d+odd)//2-((l-1)//d+odd)//2)
                            for d,s in divs[a])
        else:
            count[0] += sum(s*(r//d-(l-1)//d) for d,s in divs[a])
        b = base[l:r+1:2 if m == 1 else 1]
        e, f = a2-m*b*b, 2*a*b
        A, B = e*e-m*f*f, 2*e*f
        C, J = np.abs(A), np.abs(B)
        D, n = np.maximum(C,J), np.minimum(C,J)
        flagged = (n > 0) & (n <= H)
        ix = np.flatnonzero(n >= T)
        prev, cur = D[ix], n[ix]
        # D = w*r_prev + w_prev*h; a sought remainder has r_prev >= T.
        while ix.size:
            rem = prev % cur
            hit = (rem > 0) & (rem <= H)
            flagged[ix[hit]] = True
            keep = rem >= T
            ix, prev, cur = ix[keep], cur[keep], rem[keep]
        for j in np.flatnonzero(flagged):
            bj = int(b[j])
            if gcd(a,bj) == 1:
                count[1] += 1
                exact(m,a,bj,a2+m*bj*bj,int(A[j]),int(B[j]),count,best)

counts = {m:[0]*8 for m in (1,2)}
bests = {m:{} for m in (1,2)}
start = monotonic()
lo = START
for hi in (600_000_000, 1_200_000_000, 2_400_000_000, END):
    for m in (1,2):
        scan(m,lo,hi,counts[m],bests[m])
        print("range", (START,hi), "m",m,
              "pairs,flagged,U>2^-32,U>1,squares,coprime,convergents,wins",
              counts[m], "seconds",round(monotonic()-start,1), flush=True)
        for key,(n,d,data) in bests[m].items():
            print(key,Fraction(n,d),"(m,a,b,u,v,q,k,h,x,isqrt(x))",data,flush=True)
    lo = hi
```
