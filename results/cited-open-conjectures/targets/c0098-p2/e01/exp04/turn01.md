```python
from math import gcd
from fractions import Fraction
from itertools import combinations
from sympy import primerange, divisors, primitive_root
import numpy as np

def pair_certificate(p, h, s):
    P = [(t, pow(t, 1+h, p), pow(t, 1+h*s, p)) for t in range(p)]
    directions = set()
    for (x,y,z), (u,v,w) in combinations(P, 2):
        inv = pow(u-x, -1, p)
        directions.add(((v-y)*inv % p, (w-z)*inv % p))
    a,b,c = P[1]
    for i in range(2,p):
        d,e,f = P[i]
        for j in range(i+1,p):
            g,h1,l = P[j]
            det = (a*(e*l-f*h1)-b*(d*l-f*g)+c*(d*h1-e*g)) % p
            if det:
                return directions, (0,1,i,j,det)
    raise AssertionError("planar")

tot = checked = primes = 0
best_by_p = []
best_by_group = {}
closest = []
hits = []
for p in primerange(5, 1022):
    primes += 1
    m = p-1
    g = int(primitive_root(p))
    exp = np.array([pow(g,i,p) for i in range(m)], dtype=np.int64)
    log = np.full(p,-1,dtype=np.int64)
    log[exp] = np.arange(m)
    # Ratios 0, g, g^2, ..., g^(m-1): exactly F_p minus {1}.
    r = exp.copy()
    r[0] = 0
    inv = np.array([pow(int(x)-1,-1,p) for x in r],dtype=np.int64)
    i = np.arange(m,dtype=np.int64)
    def divided_power(e):
        v = exp[(e*i) % m].copy()
        v[0] = 0
        return (v-1)*inv % p
    best = None
    for k in divisors(m):
        k = int(k)
        if k < 3:
            continue
        h = m//k
        A = divided_power(1+h)
        nz = A != 0
        la = log[A[nz]]
        key1 = (la % h)*p
        for s in range(2,k):
            B = divided_power(1+h*s)
            lb = log[B[nz]]
            # Logarithmic encoding of (A^k, B/A^s); m encodes a zero quotient.
            key2 = np.where(lb < 0, m, (lb-s*la) % m)
            N = np.unique(key1+key2).size
            n = k//gcd(k,s)
            b0 = B[~nz]
            J = np.unique(log[b0[b0!=0]] % (m//n)).size
            eps = int(np.any(b0==0))
            D = int(k*N+n*J+eps)
            row = (D-p,p,k,h,s,D,int(N),int(J),eps)
            tot += 1
            if p<=31 or D<=p:
                dirs, witness = pair_certificate(p,h,s)
                assert len(dirs)==D, (row,len(dirs))
                checked += 1
                if D<=p:
                    hits.append((row,witness,sorted(dirs)))
            if best is None or row<best:
                best = row
            for group in (("k",min(k,10)), ("h",min(h,10))):
                if group not in best_by_group or row<best_by_group[group]:
                    best_by_group[group] = row
            if D<=p+2:
                closest.append(row)
    best_by_p.append(best)
print("rows: (D-p,p,k,h,s,D,N,J,eps)")
print("primes, parameter triples, independent pair checks:",primes,tot,checked)
print("counterexamples:",len(hits),hits[:1])
print("gap <= 2: count, first 15, last 3:",len(closest),closest[:15],closest[-3:])
print("per-prime minima, first 15:",best_by_p[:15])
print("per-prime minima, last 8:",best_by_p[-8:])
print("smallest gap by k or h (10 means >=10):",sorted(best_by_group.items()))
print("smallest exact D/p:",min((Fraction(row[5],row[1]),row) for row in best_by_p))
```
