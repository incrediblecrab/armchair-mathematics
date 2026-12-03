```python
from collections import Counter, defaultdict
from functools import lru_cache
from hashlib import sha256
from itertools import combinations
from math import gcd, lcm, prod
import numpy as np
import sympy as sp

x = sp.Symbol("x")
p = 1000000007
N = 7*600
phi = list(range(N+1))
pf = [[] for _ in phi]
for ell in range(2, N+1):
    if phi[ell] == ell:
        for t in range(ell, N+1, ell):
            phi[t] -= phi[t]//ell
            pf[t].append(ell)

def dilate(a, k):
    b = np.zeros((len(a)-1)*k+1, dtype=np.int64)
    b[::k] = a
    return b

def mul(a,b):
    # Bound every integer convolution coefficient before using int64.
    assert int(np.max(np.abs(a))) * sum(map(abs,map(int,b))) < 2**63
    return np.convolve(a,b)

@lru_cache(None)
def P(t):
    return np.array(sp.cyclotomic_poly(t,x,polys=True).all_coeffs()[::-1],
                    dtype=np.int64)

@lru_cache(None)
def psi(t):
    if t == 1:
        return np.array([1],dtype=np.int64)
    v = prod(pf[t])
    if t != v:
        return dilate(psi(v),t//v)
    ell = pf[t][-1]
    return mul(dilate(psi(t//ell),ell),P(t//ell))

groups = defaultdict(list)
for t in range(2,N+1):
    if 342 <= phi[t] <= 600:
        groups[phi[t]].append(t)

@lru_cache(None)
def norm2(t):
    a = psi(prod(pf[t]))
    return sum(int(z)**2 for z in a)

marginal = []
for D,ts in sorted(groups.items()):
    for n,m in combinations(ts,2):
        Z = lcm(n,m)**2 * max(norm2(n),norm2(m))
        if Z**25 >= 1 << (2*D):
            kind = "old" if Z**24 >= 1 << (2*D) else "new"
            marginal.append((kind,D,n,m))
assert Counter(k for k,*_ in marginal) == {"old":2088,"new":321}
assert sha256(''.join(f'{D},{n},{m}\n' for k,D,n,m in marginal
                      if k=="new").encode()).hexdigest() == \
       "032350b6f43686e0bf95dfaf263d1b6013251ecc2304c4fe7714b5a300e68d29"

indices = sorted({t for _,_,n,m in marginal for t in (n,m)})
for t in indices:
    z = mul(P(t),psi(t))
    assert len(z)==t+1 and z[0]==-1 and z[-1]==1 and not z[1:-1].any()

@lru_cache(None)
def mobius_terms(t):
    a = [(t,1)]
    for ell in pf[t]:
        a += [(d//ell,-s) for d,s in a]
    return tuple(a)

@lru_cache(512)
def cycles(n,d):
    g = gcd(n,d)
    r = n//g
    return (np.arange(g)[:,None]+d*np.arange(r)[None,:]) % n

def inverse_at(m,n):
    # Invert Phi_m at primitive n-th roots, working modulo p.
    assert m%n and n>2
    a = np.zeros(n,dtype=np.int64)
    a[0] = 1
    for d,mu in mobius_terms(m):
        if mu == -1:
            a = (a-np.roll(a,d)) % p
        else:
            I = cycles(n,d%n)
            row = a[I]
            r = I.shape[1]
            assert r > 1
            mean = ((row.sum(axis=1,keepdims=True)%p)*pow(r,-1,p))%p
            # A constant on each cycle vanishes at primitive roots.
            # Cyclic differencing this prefix sum recovers row - mean.
            a[I] = np.cumsum((row-mean)%p,axis=1)%p
    D = phi[n]
    # Reverse long division: 1/Phi_n = -psi_n mod x^n.
    qr = (-mul(a[::-1],psi(n))[:n-D])%p
    v = (a[:D]-mul(qr[::-1],P(n))[:D])%p
    return np.where(v>p//2,v-p,v)

cert = defaultdict(list)
unresolved = []
for kind,D,n,m in marginal:
    if m%n == 0:
        unresolved.append((kind,D,n,m,"nested indices"))
        continue
    U,V = inverse_at(n,m),inverse_at(m,n)
    # Check the lift in Z[x], not merely in F_p[x].
    uP,vQ = mul(U,P(n)),mul(V,P(m))
    assert int(np.max(np.abs(uP)))+int(np.max(np.abs(vQ))) < 2**63
    identity = uP+vQ
    if identity[0] != 1 or identity[1:].any():
        unresolved.append((kind,D,n,m,"lift failed integer identity"))
        continue
    h = sum(abs(int(u)-int(v)) for u,v in zip(U,V))
    assert h>0
    margin = D-(h**25-1).bit_length()
    if h**25 >= 1<<D:
        unresolved.append((kind,D,n,m,("h^25 too large",h)))
    cert[kind].append((D,n,m,1,h,margin))

for kind in ("old","new"):
    rows = cert[kind]
    if rows:
        digest = sha256(''.join(','.join(map(str,row))+'\n'
                                for row in rows).encode()).hexdigest()
        print(kind, "verified integer identities:",len(rows),
              "smallest D-ceil(log2(h^25)):",min(rows,key=lambda a:a[-1]),
              "largest h:",max(rows,key=lambda a:a[-2]),
              "SHA256 of ASCII D,n,m,c,h,margin rows:",digest)
print("unresolved:",len(unresolved),unresolved,flush=True)
```
