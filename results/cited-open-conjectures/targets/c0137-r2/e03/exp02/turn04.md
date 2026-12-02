```python
from functools import lru_cache
from math import gcd, isqrt
from struct import Struct
from time import monotonic

start = monotonic()

def trim(a):
    while a and not a[-1]:
        a.pop()
    return a

def stretch(f, p):
    a = [0] * (p*(len(f)-1)+1)
    a[::p] = f
    return a

def zdiv(a, b):
    assert b[-1] == 1
    r = list(a)
    q = [0] * max(0, len(r)-len(b)+1)
    nz = [(j,v) for j,v in enumerate(b[:-1]) if v]
    for i in reversed(range(len(q))):
        c = q[i] = r.pop()
        if c:
            for j,v in nz:
                r[i+j] -= c*v
    return q, trim(r)

@lru_cache(None)
def cyc(n):
    if n == 1:
        return (-1,1)
    p = next((k for k in range(2,isqrt(n)+1) if n%k == 0), n)
    f = cyc(n//p)
    a = stretch(f,p)
    if (n//p)%p:
        a,r = zdiv(a,f)
        assert not r
    return tuple(a)

bases = [(a,b) for a in range(2,61) for b in range(a+1,61)
         if gcd(a,b)==1 and b!=2*a and len(cyc(a))==len(cyc(b))<=13]
cases = []
for a,b in sorted(bases, key=lambda ab: (ab!=(5,12), ab)):
    ps = [p for p in range(3,600,2) if a*b%p and b*p>500
          and all(p%q for q in range(2,isqrt(p)+1))][:2]
    cases.extend((a,b,p) for p in ps)

D = max((len(cyc(a))-1)*(p-1) for a,b,p in cases)
# phi(j)^2 >= j/2, by the prime-power product formula.
lim = 2*D*D
tot = list(range(lim+1))
for q in range(2,lim+1):
    if tot[q]==q:
        for i in range(q,lim+1,q):
            tot[i] -= tot[i]//q
orders = [j for j in range(1,lim+1) if tot[j]<=D]

def bits(f):
    return sum((c&1)<<i for i,c in enumerate(f))

@lru_cache(None)
def cbits(j):
    return bits(cyc(j))

def strip(S):
    r, removed = list(S), []
    for j in orders:
        if tot[j] >= len(r):
            continue
        u,v = bits(r),cbits(j)
        while u.bit_length() >= v.bit_length():
            u ^= v << (u.bit_length()-v.bit_length())
        if u:
            continue
        while len(r)>tot[j]:
            q,rem = zdiv(r,cyc(j))
            if rem:
                break
            removed.append(j)
            r = q
    return r,removed

def trace(r):
    assert r == r[::-1] and len(r)%2
    d = len(r)//2
    H = [r[d]]+[0]*d
    u,v = [2],[0,1]
    for i in range(1,d+1):
        for j,c in enumerate(v):
            H[j] += r[d+i]*c
        w = [0]+v
        for j,c in enumerate(u):
            w[j] -= c
        u,v = v,w
    return H

def sign_bracket(H):
    for den in (1,2,4,8,16,32,64):
        prev = None
        for n in range(-2*den,2*den+1):
            v,scale = H[-1],1
            for c in H[-2::-1]:
                scale *= den
                v = n*v + c*scale
            if v==0 and abs(n)<2*den:
                return ("root",n,den)
            if prev is not None and prev*v<0:
                return (n-1,n,den,1 if prev>0 else -1,1 if v>0 else -1)
            prev = v
    return None

def pdiv(a,b,p):
    r = list(a)
    q = [0]*max(0,len(r)-len(b)+1)
    inv = pow(b[-1],-1,p)
    nz = [(j,c) for j,c in enumerate(b[:-1]) if c]
    for i in reversed(range(len(q))):
        c = q[i] = r.pop()*inv%p
        if c:
            for j,v in nz:
                r[i+j] = (r[i+j]-c*v)%p
    return q,trim(r)

def pgcd(a,b,p):
    while b:
        a,b = b,pdiv(a,b,p)[1]
    inv = pow(a[-1],-1,p)
    return [c*inv%p for c in a]

def mod_degrees(H,p):
    d = len(H)-1
    if H[-1]%p==0:
        return None
    inv = pow(H[-1],-1,p)
    h = [v*inv%p for v in H]
    if len(pgcd(h,trim([i*h[i]%p for i in range(1,d+1)]),p))!=1:
        return None
    if d==1:
        return [1]
    # Packed columns of the Frobenius map, Y^i -> Y^(p*i) mod h.
    # A dot product fits each 32-bit slot without carrying.
    assert d*(p-1)**2 < 2**32
    fmt = Struct("<"+"I"*d)
    row = [1]+[0]*(d-1)
    cols = []
    tab = [[(-c*t)%p for t in h[:-1]] for c in range(p)]
    for i in range(d):
        cols.append(int.from_bytes(fmt.pack(*row),"little"))
        if i+1<d:
            for _ in range(p):
                top = row[-1]
                row = [0]+row[:-1]
                if top:
                    row = [(u+v)%p for u,v in zip(row,tab[top])]
    u = [0,1]+[0]*(d-2)
    left,ds,k = h,[],1
    while len(left)-1 >= 2*k:
        w = sum(c*v for c,v in zip(u,cols) if c)
        u = [c%p for c in fmt.unpack(w.to_bytes(fmt.size,"little"))]
        v = u[:]
        v[1] = (v[1]-1)%p
        g = pgcd(left,trim(v),p)
        if len(g)>1:
            assert (len(g)-1)%k==0
            ds.extend([k]*((len(g)-1)//k))
            left,rr = pdiv(left,g,p)
            assert not rr
        k += 1
    if len(left)>1:
        ds.append(len(left)-1)
    assert sum(ds)==d
    return ds

print("Testing the first two eligible primes for each base, seed first.", flush=True)
done = 0
for a,b,p in cases:
    if monotonic()-start > 210:
        break
    A,B = cyc(a*p),cyc(b*p)
    for n,Q in ((a,A),(b,B)):
        q,r = zdiv(stretch(cyc(n),p),cyc(n))
        assert not r and tuple(q)==Q
    S = [v+w for v,w in zip(A,B)]
    R,removed = strip(S)
    if len(R)==1:
        print((a,b,p),"cyclotomic orders",removed,"residual constant",R[0],flush=True)
        done += 1
        continue
    H = trace(R)
    bracket = sign_bracket(H)
    d = len(H)-1
    possible = (1<<(d+1))-1
    target = 1 | (1<<d)
    cert = []
    for ell in (3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97):
        if monotonic()-start > 215:
            break
        ds = mod_degrees(H,ell)
        if ds is None:
            continue
        mask = 1
        for j in ds:
            mask |= mask<<j
        if possible & mask != possible:
            possible &= mask
            cert.append((ell,ds))
        if possible==target:
            break
    print((a,b,p),"indices",(a*p,b*p),"removed orders",removed,
          "residual degree",len(R)-1,"trace irreducible certified",possible==target,
          "interior bracket (left numerator,right numerator,denominator,signs)",bracket,
          "trace degree witnesses",cert,flush=True)
    done += 1
print("processed",done,"of",len(cases),flush=True)
```
