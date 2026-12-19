```python
from math import factorial, prod, log
from fractions import Fraction
from time import monotonic
from functools import lru_cache
import numpy as np
from sympy import isprime

start = monotonic()
deadline = start + 245

@lru_cache(None)
def prime(i):
    p = (prime(i-1) if i else (1 << 30) + 1) - 16384
    while not isprime(p):
        p -= 16384
    return p

def integer_det(A):
    prev, sign = 1, 1
    for i in range(len(A)-1):
        if not A[i][i]:
            j = next((j for j in range(i+1, len(A)) if A[j][i]), None)
            if j is None:
                return 0
            A[i], A[j] = A[j], A[i]
            sign = -sign
        pivot = A[i][i]
        for row in A[i+1:]:
            b = row[i]
            for j in range(i+1, len(A)):
                row[j] = (pivot*row[j] - b*A[i][j]) // prev
        prev = pivot
    return sign*A[-1][-1]

def inverse_batch(a, p):
    levels = []
    while len(a) > 1:
        levels.append(a)
        a = a[::2] * a[1::2] % p
    v = np.array([pow(int(a[0]), -1, p)], dtype=np.int64)
    for a in reversed(levels):
        u = np.empty_like(a)
        u[::2] = v*a[1::2] % p
        u[1::2] = v*a[::2] % p
        v = u
    return v

def residues(N, J, D, L, rev, minusone, p):
    g = 2
    while True:
        w = pow(g, (p-1)//L, p)
        if pow(w, L//2, p) != 1:
            break
        g += 1
    roots = [1]
    for _ in range(1, L):
        roots.append(roots[-1]*w % p)
    roots = np.array(roots, dtype=np.int64)
    x = roots[:L//2]
    n = np.arange(N+J[-1])[:, None]
    m = np.ones((len(n), len(x)), dtype=np.int64)
    for h in range(1, len(n)):
        m[h:] = m[h:] * ((h+(n[h:]+1-h)*x) % p) % p
    A = m[np.arange(N)[:, None]+J]
    det = np.ones_like(x)
    for i in range(N-1):
        for e in np.flatnonzero(A[i,i] == 0):
            nz = np.flatnonzero(A[i+1:,i,e])
            if len(nz):
                j = i+1+nz[0]
                A[[i,j],i:,e] = A[[j,i],i:,e]
                det[e] = -det[e]
            else:
                det[e] = 0
                A[i,i,e] = 1
        z = A[i,i]
        det = det*z % p
        mult = A[i+1:,i]*inverse_batch(z,p) % p
        sub = A[i+1:,i+1:]
        sub[:] = (sub - mult[:,None,:]*A[i,i+1:]) % p
    vals = np.empty(L, dtype=np.int64)
    vals[:len(x)] = det*A[-1,-1] % p
    vals[L//2] = minusone % p
    j = np.arange(1,L//2)
    vals[L-j] = vals[j]*roots[-D*j % L] % p
    v = vals[rev]
    h = 1
    while h < L:
        blocks = v.reshape(-1,2*h)
        left = blocks[:,:h].copy()
        right = blocks[:,h:] * roots[-np.arange(h)*(L//(2*h)) % L] % p
        blocks[:,:h] = (left+right) % p
        blocks[:,h:] = (left-right) % p
        h *= 2
    v = v*pow(L,-1,p) % p
    assert not v[D+1:].any() and np.array_equal(v[:D+1],v[D::-1])
    return v[:D//2+1]

def scan(N):
    J = [j+j*j//N for j in range(N)]
    D = N*(N-1)//2+sum(J)
    d, L = D+N, 1 << D.bit_length()
    assert L <= 16384
    rev = [0]
    while len(rev) < L:
        rev = [2*x for x in rev]+[2*x+1 for x in rev]
    rev = np.array(rev)
    def value(t):
        m = [prod(h+(n+1-h)*t for h in range(1,n+1)) for n in range(N+J[-1])]
        return integer_det([[m[i+j] for j in J] for i in range(N)])
    minusone = value(-1)
    # Convexity of n log(n+1) makes the sorted matching the maximal
    # product of m_{i+J_j}(1) in the Leibniz expansion.
    bound = factorial(N)*prod((i+j+1)**(i+j) for i,j in enumerate(J))
    c, mod, i = [0]*(D//2+1), 1, 0
    while mod <= 2*bound:
        if monotonic() > deadline:
            print("Unfinished, excluded:", N, "at", mod.bit_length(), "of",
                  (2*bound).bit_length(), "CRT bits", flush=True)
            return None
        p = prime(i)
        u = residues(N,np.array(J),D,L,rev,minusone,p)
        inv = pow(mod,-1,p)
        c = [a + mod*((int(b)-a)*inv % p) for a,b in zip(c,u)]
        mod *= p
        i += 1
    c = [a-mod if 2*a > mod else a for a in c]
    c = [c[min(k,D-k)] for k in range(D+1)]
    assert c[0] == prod(factorial(x) for x in J)*prod(
        x-y for j,x in enumerate(J) for y in J[:j])
    assert sum(c) == value(1) and sum(a << k for k,a in enumerate(c)) == value(2)
    neg = next(((k,a) for k,a in enumerate(c) if a<0), None)
    if neg:
        print("COUNTEREXAMPLE:", N,J,D,neg, flush=True)
        return False
    ratios = [10000*k*c[k]//((D-k+1)*c[k-1]) if c[k-1] else None
              for k in (N,D//3)]
    norm = [round(float(Fraction(c[k],c[0]*d**k))/log(d)**k,8) for k in (1,2,4)]
    print("N,D",N,D,"positive",sum(a>0 for a in c),"strict rises",
          sum(c[k]>c[k-1] for k in range(1,D//2+1)),"of",D//2,
          "fixed k normalized",norm,"floor(10000 * binomial-adjusted adjacent ratio)"
          " at N,D//3",ratios,"CRT primes",i,"sec",round(monotonic()-start,1),flush=True)
    return D+1

total = 0
for N in (19,21,23,25,26,27,28,29,30,31,32,36,40):
    count = scan(N)
    if not count:
        break
    total += count
print("New full ordinary coefficient positions checked:", total)
```
