```python
from itertools import combinations
from math import prod
from time import monotonic
import numpy as np

end = monotonic() + 220
P = [n for n in range(2, 3001) if all(n % k for k in range(2, int(n**0.5)+1))]

def cyclo(n):
    if n == 1:
        return [-1, 1]
    d, terms, m = n, [(n, 1)], n
    for p in P:
        if m % p == 0:
            terms += [(j//p, -e) for j,e in terms]
            d = d//p*(p-1)
            while m % p == 0:
                m //= p
        if m == 1:
            break
    if m > 1:
        assert all(m % k for k in range(2, int(m**0.5)+1))
        terms += [(j//m, -e) for j,e in terms]
        d = d//m*(m-1)
    a = [1]+[0]*d
    for j,e in terms:
        if e == 1:
            for i in range(d,j-1,-1):
                a[i] -= a[i-j]
        else:
            for i in range(j,d+1):
                a[i] += a[i-j]
    return a

def eval2(a):
    s = 0
    for c in reversed(a):
        s = 2*s+c
    return s

def divexact(a,f):
    w, d = a[:], len(f)-1
    q = [0]*(len(a)-d)
    for i in reversed(range(len(q))):
        q[i] = w[i+d]
        if q[i]:
            for j,c in enumerate(f):
                w[i+j] -= q[i]*c
    return None if any(w) else q

def strip(E):
    d = len(E)-1
    assert d < 5760  # Six distinct prime divisors force phi(k) >= 5760.
    B = 5*d          # With at most five, k/phi(k) <= 77/16.
    vals = [0]+[(1<<k)-1 for k in range(1,B+1)]
    R, v, removed = E, eval2(E), []
    for k in range(1,B+1):
        for j in range(2*k,B+1,k):
            vals[j] //= vals[k]
        if v % vals[k]:
            continue
        f = cyclo(k)
        e = 0
        while len(R) >= len(f):
            Q = divexact(R,f)
            if Q is None:
                break
            R, v, e = Q, v//vals[k], e+1
        if e:
            removed.append((k,e))
    return R,removed

def trace_poly(R):
    assert R == R[::-1] and len(R)%2 == 1
    h = len(R)//2
    T = [R[h]]+[0]*h
    prev,cur = [2],[0,1]
    for j in range(1,h+1):
        for i,c in enumerate(cur):
            T[i] += R[h+j]*c
        nxt = [0]+cur
        for i,c in enumerate(prev):
            nxt[i] -= c
        prev,cur = cur,nxt
    assert T[-1] == 1 and eval2(T) == sum(R)
    return T

def trim(a):
    nz = np.flatnonzero(a)
    return a[:int(nz[-1])+1] if len(nz) else a[:0]

def gcddeg(f,g,p):
    a,b = f.copy(),trim(g.copy())
    while len(b):
        d = len(b)-1
        if not d:
            return 0
        inv = pow(int(b[-1]),-1,p)
        for k in range(len(a)-1,d-1,-1):
            z = int(a[k])*inv % p
            if z:
                a[k-d:k+1] -= z*b
        a,b = b,trim(a[:d]%p)
    return len(a)-1

def factor_degrees(t,p):
    f = np.array([c%p for c in t], dtype=np.int64)
    n = len(f)-1
    if gcddeg(f, np.arange(1,n+1)*f[1:]%p, p):
        return None
    cols = np.zeros((n,n),dtype=np.int64)
    v = cols[0].copy()
    v[0] = 1
    for i in range(n):
        cols[i] = v
        for _ in range(p):
            z = v[-1]
            v[1:] = v[:-1]
            v[0] = 0
            v = (v-z*f[:-1]) % p
    M = cols.T.copy()
    X = cols[0].copy()
    X[:2] = [0,1]
    v, ds = X, []
    for j in range(1,n//2+1):
        v = (M @ v) % p
        m = gcddeg(f,(v-X)%p,p)-sum(k for k in ds if j%k == 0)
        assert m >= 0 and m%j == 0
        ds.extend([j]*(m//j))
        left = n-sum(ds)
        if left < 2*(j+1):
            if left:
                ds.append(left)
            break
    assert sum(ds) == n
    return ds

def witness(a,q,disc=False):
    for p in P:
        if (p-1)%q:
            continue
        X = np.arange(p,dtype=np.int64)
        z = np.zeros(p,dtype=np.int64)
        for c in reversed(a):
            z = (z*X+(c%p))%p
        for b in map(int,np.flatnonzero(z == 0)):
            u = (b*b-4)%p if disc else b
            pw = pow(u,(p-1)//q,p)
            if not u or pw == 1:
                continue
            slope = 0
            for i in reversed(range(1,len(a))):
                slope = (slope*b+i*a[i]) % p
            if slope:
                return p,b,slope,pw

def test(ps):
    N = prod(ps)
    A = cyclo(N)
    E = A[::2]
    S = [a+b for a,b in zip(A,cyclo(2*N),strict=True)]
    assert S[::2] == [2*c for c in E] and not any(S[1::2])
    R,removed = strip(E)
    print("N,degE,heightE,cyclotomic(index,mult),degR:",
          N,len(E)-1,max(map(abs,E)),removed,len(R)-1,flush=True)
    if len(R) == 1:
        return
    T = trace_poly(R)
    h = len(T)-1
    mask = (1<<(h+1))-1
    cert = []
    for p in P:
        if p > 101 or mask.bit_count() == 2 or monotonic() >= end:
            break
        ds = factor_degrees(T,p)
        if ds is not None:
            bits = 1
            for k in ds:
                bits |= bits<<k
            if mask & bits != mask:
                mask &= bits
                cert.append((p,ds))
    print("T degree certificate:",cert,"survivors:",
          [i for i in range(h+1) if mask>>i&1],flush=True)
    print("discriminant (p,b,slope,power):",witness(T,2,True),flush=True)
    print("lift (q,p/b/slope/power), D=1 for q=2 and D=q otherwise:",
          [(q,witness(R,q)) for q in (2,*ps)],flush=True)

# For N <= 3200 one has p1 < 15, p2 < 33, so balance gives p3 < 48.
cores = sorted((prod(ps),ps) for ps in combinations([p for p in P if 2<p<48],3)
               if ps[2]+1 < ps[0]+ps[1] and 715 < prod(ps) <= 3200)
print("additional balanced cores:",cores,flush=True)
for N,ps in cores:
    if monotonic() >= end:
        break
    test(ps)
```
