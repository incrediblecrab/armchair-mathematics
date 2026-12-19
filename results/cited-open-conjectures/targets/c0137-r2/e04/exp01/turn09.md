```python
from functools import lru_cache
from collections import Counter
import time
import numpy as np
import sympy as sp

# Lift whole 2-adic trace blocks to precision 256. A rational monic
# divisor must select a subset whose evaluations divide the known T-values.
start = time.monotonic()
K, M = 8, 256

class Budget(Exception):
    pass

def divrem(a, b):
    q = 0
    while (j := a.bit_length() - b.bit_length()) >= 0:
        q ^= 1 << j
        a ^= b << j
    return q, a

def exact(a,b):
    q,r = divrem(a,b)
    assert r == 0
    return q

def gcd2(a,b):
    while b:
        a,b = b,divrem(a,b)[1]
    return a

def inverse(a,b):
    u,v = 1,0
    while a != 1:
        assert a
        j = a.bit_length()-b.bit_length()
        if j < 0:
            a,b,u,v = b,a,v,u
        else:
            a ^= b<<j
            u ^= v<<j
    return u

# One 32-bit slot per polynomial coefficient; multiplication cannot
# carry between slots (one operand always has degree <= 1000 here).
@lru_cache(None)
def eight(v):
    return sum(((v>>i)&1)<<(32*i) for i in range(8)).to_bytes(32,"little")

def pack(v):
    return int.from_bytes(b"".join(map(eight,v.to_bytes((v.bit_length()+7)//8,"little"))),"little")

def bitplane(v,j):
    raw = v.to_bytes(4*((v.bit_length()+31)//32),"little")
    a = np.frombuffer(raw,dtype="<u4")
    return int.from_bytes(np.packbits(((a>>j)&1).astype("uint8"),bitorder="little").tobytes(),"little")

def gfprod(a,b):
    return bitplane(pack(a)*pack(b),0)

@lru_cache(None)
def phi2(m):
    if sp.isprime(m):
        return (1<<m)-1
    v = (1<<m)|1
    for d in sp.divisors(m)[:-1]:
        v = exact(v,phi2(d))
    return v

@lru_cache(None)
def orbit(m):
    r,a = 1,2%m
    while a not in (1,m-1):
        a,r = 2*a%m,r+1
    return r

@lru_cache(None)
def reciprocal_orbits(m):
    r = orbit(m)
    base = phi2(m)
    fs = [base]
    # Traces of z^k+z^-k separate the Frobenius orbits of z+z^-1.
    for k in range(1,m+1):
        if all(g.bit_length()-1==2*r for g in fs):
            return tuple(fs)
        L,a = 0,k%m
        for _ in range(r):
            L ^= (1<<a) ^ (1<<((-a)%m))
            a = 2*a%m
        nxt = []
        for g in fs:
            if g.bit_length()-1==2*r:
                nxt.append(g)
            else:
                h = gcd2(g,L)
                nxt.extend((h,exact(g,h)) if h not in (1,g) else (g,))
        fs = nxt
    raise AssertionError("orbit separation failed")

def shifted_power(g,e):
    return sum(((g>>i)&1)<<(e*i) for i in range(g.bit_length()))

def lift_factor(g,Fbits,Fpacked):
    # F = g*h mod 2, (g,h)=1. Only g is required to remain monic.
    h = exact(Fbits,g)
    inv = inverse(divrem(h,g)[1],g)
    G,H = pack(g),pack(h)
    for j in range(1,K):
        err = bitplane(G*H,j) ^ bitplane(Fpacked,j)
        dg = divrem(gfprod(divrem(err,g)[1],inv),g)[1]
        dh = exact(err ^ gfprod(h,dg),g)
        G += pack(dg)<<j
        H += pack(dh)<<j
    assert all(bitplane(G*H,j)==bitplane(Fpacked,j) for j in range(K))
    a = list(map(int,np.frombuffer(G.to_bytes(4*g.bit_length(),"little"),dtype="<u4")))
    assert a==a[::-1] and a[0]==1
    return a

def values(a):
    b = len(a)//2
    assert len(a)==2*b+1
    ev = []
    for t in (2,-2,1,0,-1):
        v,L0,L1 = a[b],2,t
        for i in range(1,b+1):
            v += a[b+i]*L1
            L0,L1 = L1,(t*L1-L0)%M
        ev.append(v%M)
    s0,s1 = 2,-1
    z = a[b]*(1<<b)
    for i in range(1,b+1):
        z += a[b+i]*(1<<(b-i))*s1
        s0,s1 = s1,(-s1-4*s0)%M
    return tuple(ev+[z%M])

def signed_divisors(n):
    return {s*d%M for d in sp.divisors(abs(n)) for s in (-1,1)}

def run(p, full=False):
    # In the previous energy bound log(8p) < 0.694*bit_length(8p).
    # Round up conservatively using integers. Full mode needs no such bound.
    L = 694*(8*p).bit_length()
    hi = p-1 if full else min(p-1,25*L*(L+300)//9000000+1)
    A,B = (k&-k for k in (p-1,p+1))
    e1 = (A+B-2)//2
    specs = []
    if e1<=hi:
        specs.append((1,A+B,e1))
    for k,e in ((p-1,A),(p+1,B)):
        for m in sp.divisors(k//e):
            if m>3 and orbit(m)*e<=hi:
                specs.append((m,e,orbit(m)*e))
    Fbits = (1<<(2*p+1)) ^ (1<<(p+2)) ^ (1<<p) ^ 2
    Fpacked = sum(1<<(32*i) for i in (1,2*p+1,p+2,p))
    Fpacked += sum(2<<(32*i) for i in (0,2,2*p,2*p+2))
    blocks = []
    for m,e,b in specs:
        if time.monotonic()-start>263:
            raise TimeoutError
        orbs = (3,) if m==1 else reciprocal_orbits(m)
        if len(blocks)+len(orbs)>60:
            raise Budget
        for g in orbs:
            a = lift_factor(shifted_power(g,e),Fbits,Fpacked)
            if m==1:
                # The cleared polynomial contains an extra Phi_4.
                q = [0]*(len(a)-2)
                for i in range(len(q)-1,-1,-1):
                    q[i] = a[i+2]
                    a[i] = (a[i]-q[i])%M
                assert a[:2]==[0,0]
                a = q
            assert len(a)==2*b+1
            blocks.append((b,values(a)))
    blocks.sort(reverse=True)
    allowed = [signed_divisors(2)]*3 + [
        signed_divisors(1+(-1)**((p-1)//2)*p),
        signed_divisors(1+(p if p%3==1 else -p)), {1,M-1}]
    nodes,leaves = 0,0
    live = []
    def visit(i,d,vs):
        nonlocal nodes,leaves
        nodes += 1
        if nodes>450000:
            raise Budget
        if i==len(blocks):
            if d:
                leaves += 1
                if all(z in a for z,a in zip(vs,allowed)):
                    live.append((d,vs))
            return
        visit(i+1,d,vs)
        b,w = blocks[i]
        if d+b<=hi:
            visit(i+1,d+b,tuple(x*y%M for x,y in zip(vs,w)))
    visit(0,0,(1,)*6)
    return hi,len(blocks),leaves,live

for p in (5,7,11,13,17,19,23,29,31):
    hi,n,c,live = run(p,True)
    assert not live, (p,live)
print("Whole-block Hensel/evaluation cross-checks passed.",flush=True)
counts = Counter()
missed, examples = [],[]
last = None
for p in sp.primerange(1601,50000):
    if time.monotonic()-start>258:
        break
    try:
        # First few cases use all degrees, independent of analytic estimates.
        hi,n,c,live = run(p,full=(p in (1601,1607) and p<2000))
    except Budget:
        counts["budget"]+=1
        missed.append(p)
    except TimeoutError:
        break
    else:
        key = "survives" if live else "excluded"
        counts[key]+=1
        if live:
            missed.append(p)
        if len(examples)<8:
            examples.append((p,hi,n,c,len(live),live[:1]))
            print("p, max degree, blocks, nonempty subsets, survivors, example:",
                  examples[-1],flush=True)
    last=p
    if sum(counts.values())%100==0:
        print("progress",p,dict(counts),flush=True)
print("last fully processed or budget-labeled:",last,"counts:",dict(counts))
print("first non-excluded primes:",missed[:30])
```
