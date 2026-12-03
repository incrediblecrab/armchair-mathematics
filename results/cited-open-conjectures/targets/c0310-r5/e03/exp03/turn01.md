```python
from math import factorial, prod, log
from fractions import Fraction
from functools import lru_cache
from time import monotonic
import numpy as np
from sympy import nextprime

@lru_cache(None)
def moment(n, k):
    c = [1] + [0]*k
    for h in range(1, n+1):
        for j in range(min(h, k), 0, -1):
            c[j] = h*c[j] + (n+1-h)*c[j-1]
        c[0] *= h
    return c

primes = []
def enough_primes(bound):
    Q = 1
    i = 0
    while Q <= 2*bound:
        if i == len(primes):
            primes.append(int(nextprime(primes[-1] if primes else 2**27)))
        Q *= primes[i]
        i += 1
    return primes[:i], Q

def residues(J, k, ps):
    r = len(J)
    p = np.array(ps, dtype=np.int64)
    assert (k+1)*max(ps)**2 < 2**63 and min(ps) > J[-1]+r
    entries = {}
    for n in {i+j for i in range(r) for j in J}:
        entries[n] = [[v % q for q in ps] for v in moment(n,k)]
    A = np.array([[entries[i+j] for j in J] for i in range(r)],
                 dtype=np.int64).transpose(2,0,1,3).copy()
    det = np.zeros((k+1,len(ps)), dtype=np.int64)
    det[0] = 1
    for i in range(r):
        pivot = A[:,i,i,:]
        inv = np.array([pow(int(x), -1, q) for x,q in zip(pivot[0],ps)],
                       dtype=np.int64)
        det = np.stack([(det[:h+1]*pivot[h::-1]).sum(axis=0) % p
                        for h in range(k+1)])
        if i+1 == r:
            break
        L = A[:,i+1:,i,:].copy()
        for h in range(k+1):
            if h:
                L[h] -= (L[:h]*pivot[h:0:-1,None,:]).sum(axis=0)
            L[h] = (L[h] % p)*inv % p
        for h in range(k+1):
            block = A[h,i+1:,i+1:,:]
            for u in range(h+1):
                block -= L[u,:,None,:]*A[h-u,i,None,i+1:,:]
            block %= p
    return det.T.tolist()

def reconstruct(ps, rows):
    nodes = list(zip(ps, rows))
    while len(nodes) > 1:
        layer = []
        for i in range(1,len(nodes),2):
            a,x = nodes[i-1]
            b,y = nodes[i]
            inv = pow(a,-1,b)
            layer.append((a*b, [s+a*((t-s)*inv % b) for s,t in zip(x,y)]))
        if len(nodes) % 2:
            layer.append(nodes[-1])
        nodes = layer
    Q,x = nodes[0]
    return Q, [v-Q if 2*v>Q else v for v in x]

def direct(J,k):
    # Independent determinant expansion by subsets over Z[t]/(t^(k+1)).
    r = len(J)
    f = {0:[1]+[0]*k}
    for i in range(r):
        g = {}
        for mask,c in f.items():
            for j,v in enumerate(J):
                if mask >> j & 1:
                    continue
                sign = (-1)**((mask >> (j+1)).bit_count())
                a = moment(i+v,k)
                b = g.setdefault(mask | (1<<j), [0]*(k+1))
                for h in range(k+1):
                    b[h] += sign*sum(c[u]*a[h-u] for u in range(h+1))
        f = g
    return f[(1<<r)-1]

def collision(J,d):
    # Insert sum(x_i^2) by shifting one column exponent by 2, then divide
    # by the radial second moment d(d+1).
    return sum((j+1)*(j+2)*prod(Fraction(j+2-l,j-l) for l in J if l!=j)
               for j in J) / (d*(d+1))

def test(N,shift):
    J = [shift+j+j*j//N for j in range(N)]
    D = N*(N-1)//2 + sum(J)
    d = D+N
    bound = factorial(N)*(J[-1]+N)**D
    ps,Q = enough_primes(bound)
    rows = []
    for i in range(0,len(ps),96):
        rows.extend(residues(J,N,ps[i:i+96]))
    q,c = reconstruct(ps,rows)
    assert q == Q > 2*bound and all(abs(v)<=bound for v in c)
    assert c[0] == prod(factorial(j) for j in J)*prod(
        j-l for j in J for l in J if l<j)
    if N <= 5:
        assert c == direct(J,N)
    bad = [i for i,v in enumerate(c) if v <= 0]
    if bad:
        print("NONPOSITIVE",N,J,D,[(i,hex(c[i])) for i in bad],flush=True)
    # Diagnostic only: kth root of k! c_k/c_0, divided by d log d.
    def scale(k):
        return round((factorial(k)*c[k]/c[0])**(1/k)/(d*log(d)),6) if c[k]>0 else None
    nq = N*collision(J,d)
    print("N,shift,D,primes,nonpositive,k=N coefficient (or bits,residue mod 1000000007),"
          "scale4,scaleN,N*E(Q):", N,shift,D,len(ps),bad,
          c[N] if N<=3 else (c[N].bit_length(),c[N]%1000000007),
          scale(4) if N>=4 else None,scale(N),str(nq),flush=True)

start = monotonic()
for N in [*range(2,13),14,16,20]:
    for shift in (0,N*N):
        test(N,shift)
    print("elapsed",round(monotonic()-start,2),flush=True)
```
