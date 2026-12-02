```python
from functools import lru_cache
import numpy as np
from sympy import cyclotomic_poly

try:
    from flint import nmod_poly
except ImportError:
    nmod_poly = None

@lru_cache(None)
def phi(d):
    return [int(c) for c in reversed(cyclotomic_poly(d, polys=True).all_coeffs())]

def extract(p, q):
    n = (p - 1) * (q - 1)
    a = [1, -1] + [0] * (n - 1)
    for r in (p, q):
        for j in range(r, n + 1):
            a[j] += a[j-r]
    check = [0] * (p*q + 2)
    for j, c in enumerate(a):
        for k, s in ((0, 1), (p, -1), (q, -1), (p+q, 1)):
            check[j+k] += s*c
    assert [(j,c) for j,c in enumerate(check) if c] == [
        (0,1), (1,-1), (p*q,-1), (p*q+1,1)]
    e = a[::2]
    t = (q-1)//2
    assert [sum(e[j::t]) for j in range(t)] == [1] + [0]*(t-1)
    return e

def quotient(f, g):
    if len(f) < len(g):
        return None
    r = f[:]
    b = [0]*(len(f)-len(g)+1)
    for j in reversed(range(len(b))):
        b[j] = c = r[j+len(g)-1]
        if c:
            for i, v in enumerate(g):
                r[j+i] -= c*v
    return None if any(r) else b

def strip(e):
    D = len(e)-1
    # Six distinct prime divisors force phi(d) >= 5760.
    # Otherwise d/phi(d) <= 2310/480 < 5.
    assert D < 5760 and max(map(abs,e)) <= 1
    N = 5*D
    a = np.array(e, dtype=np.int64)
    corr = np.correlate(a, a, 'full')[D:]
    R = np.zeros(N+1, dtype=np.int64)
    for m in range(1,N+1):
        R[m] = m*(corr[0] + 2*corr[m::m].sum())
    for m in range(1,N//2+1):
        R[2*m::m] -= R[m]
    # R[d] = sum over primitive d-th roots z of |E(z)|^2.
    assert min(R[1:]) >= 0
    h, removed = e[:], []
    for d in range(1,N+1):
        if R[d] == 0:
            k = 0
            while (v := quotient(h, phi(d))) is not None:
                h = v
                k += 1
            assert k > 0
            removed.append((d,k))
    return h, removed

def rem2(a,b):
    while a.bit_length() >= b.bit_length():
        a ^= b << (a.bit_length()-b.bit_length())
    return a

def quo2(a,b):
    q = 0
    while a.bit_length() >= b.bit_length():
        j = a.bit_length()-b.bit_length()
        q |= 1 << j
        a ^= b << j
    assert not a
    return q

def gcd2(a,b):
    while b:
        a,b = b,rem2(a,b)
    return a

sqbyte = [sum(((v>>i)&1) << (2*i) for i in range(8)).to_bytes(2,'little')
          for v in range(256)]

def degrees2(h):
    f = sum((c&1)<<i for i,c in enumerate(h))
    deriv = sum((h[i]&1)<<(i-1) for i in range(1,len(h),2))
    g = gcd2(f,deriv)
    if g != 1:
        print("mod 2: repeated, gcd degree", g.bit_length()-1, flush=True)
        return None
    z,d,out = 2,1,[]
    while 2*d <= f.bit_length()-1:
        raw = z.to_bytes((z.bit_length()+7)//8,'little')
        z = rem2(int.from_bytes(b''.join(sqbyte[v] for v in raw),'little'),f)
        g = gcd2(f,z^2)
        if g != 1:
            k,r = divmod(g.bit_length()-1,d)
            assert not r
            out.extend([d]*k)
            f = quo2(f,g)
            z = rem2(z,f)
        d += 1
    if f != 1:
        out.append(f.bit_length()-1)
    assert sum(out) == len(h)-1
    print("mod 2: squarefree, factor degrees", out, flush=True)
    s = {0}
    for v in out:
        s |= {i+v for i in s}
    return s

def mod_sieve(h, ds, ell, possible):
    P = nmod_poly(h,ell)
    if P.gcd(P.derivative()).degree() > 0:
        print("prime",ell,"not squarefree",flush=True)
        return possible
    _, fac = P.factor()
    assert all(m == 1 for _,m in fac)
    fs = sorted((g for g,_ in fac),
                key=lambda g:(g.degree(),tuple(map(int,g.coeffs()))))
    degs = [g.degree() for g in fs]
    print("prime",ell,"factor degrees",degs,flush=True)
    if len(fs) > 20:
        print("skipping full subset enumeration at this prime",flush=True)
        return possible
    size = 1 << len(fs)
    deg = np.zeros(size,dtype=np.int32)
    for i,k in enumerate(degs):
        b = 1 << i
        deg[b:2*b] = deg[:b]+k
    alive = np.isin(deg,list(possible))
    print("proper subsets entering sieve",int(alive.sum()),flush=True)
    for d in ds:
        C = nmod_poly(phi(d),ell)
        row = [int(C.resultant(g)) % ell for g in fs]
        prod = np.ones(size,dtype=np.int32)
        for i,v in enumerate(row):
            b = 1 << i
            prod[b:2*b] = prod[:b]*v % ell
        assert prod[-1] == 1
        alive &= prod == 1
        print("d",d,"resultant residues",row,"survivors",int(alive.sum()),flush=True)
        if not alive.any():
            break
    return set(map(int,deg[alive]))

for p,q,ds in [(13,307,[3,9,17,51,153]), (7,571,[3,5,15,19,57,95,285])]:
    e = extract(p,q)
    h,removed = strip(e)
    D = len(h)-1
    print("\nu =",p*q,"E degree",len(e)-1,"cyclotomics (order,multiplicity)",
          removed,"H degree",D,flush=True)
    assert D % 2 == 0 and h[0] == h[-1] == 1
    for k in range(2*D+1):
        delta = sum((-1 if j&1 else 1)*h[j]*h[k-j]
                    for j in range(max(0,k-D),min(k,D)+1))
        if k%2 == 0:
            delta -= h[k//2]
        if delta%4:
            print("first square-lift discrepancy (exponent, exact coefficient)",
                  (k,delta),flush=True)
            break
    else:
        print("no square-lift discrepancy",flush=True)
    possible = set(range(1,D))
    s = degrees2(h)
    if s is not None:
        possible &= s
    if nmod_poly is None:
        print("python-flint unavailable; odd-prime resultant sieve pending",flush=True)
        continue
    for ell in [31,43,47,59,61]:
        possible = mod_sieve(h,ds,ell,possible)
        if not possible:
            print("CERTIFIED: H irreducible; no subsets to Hensel-lift",flush=True)
            break
    else:
        print("remaining proper factor degrees",sorted(possible),flush=True)
```
