```python
from math import comb
from functools import cache

def C(n,k):
    return comb(n,k) if 0 <= k <= n else 0

def rank(L):
    s,i,j = L
    return s+i+2*j

types = sorted(((s,i,j) for s in range(4) for i in range(7)
                for j in range(4) if s+i+2*j <= 6), key=rank)

@cache
def gaussian(q,t,s):
    if s == 0 or s == t:
        return 1
    return gaussian(q,t-1,s-1) + q**s*gaussian(q,t-1,s)

def count(q,T,L):
    t,a,b = T
    s,i,j = L
    if s > t or j > b or i > a+b-j:
        return 0
    return (gaussian(q,t,s)*q**((t-s)*(i+2*j))*C(b,j)
            *sum(C(a,i-h)*C(b-j,h)*(q+1)**h for h in range(min(i,b-j)+1)))

# Degree bounds on counts of flags below T, then below the rank-seven top.
bound = {}
for T in types:
    t,a,b = T
    bound[T] = max([0] + [e+(t-L[0])*rank(L)+min(L[1],b-L[2])
                          for L,e in bound.items() if rank(L)<rank(T) and count(2,T,L)])
Q = max(e+(3-L[0])*rank(L)+L[1] for L,e in bound.items())
M = max(i+j for s,i,j in types)
print("gamma bidegree bound",Q,M,flush=True)

def flagrows(q):
    flags = {}
    for T in types[1:]:
        f = [0]*(1 << (rank(T)-1))
        f[0] = 1
        for L,lower in flags.items():
            r = rank(L)
            if r >= rank(T):
                continue
            n = count(q,T,L)
            if n:
                bit = 1 << (r-1)
                for mask,z in enumerate(lower):
                    f[bit+mask] += n*z
        flags[T] = f
    # Group the top counts by their binom(m,k) factor.
    rows = [[0]*64 for _ in range(7)]
    rows[0][0] = 1
    for (s,i,j),lower in flags.items():
        k = i+j
        n = count(q,(3,0,k),(s,i,j))
        bit = 1 << (s+i+2*j-1)
        for mask,z in enumerate(lower):
            rows[k][bit+mask] += n*z
    out = []
    for f in rows:
        for bit in (1,2,4,8,16,32):
            for mask in range(64):
                if mask & bit:
                    f[mask] -= f[mask^bit]
        g = [0]*4
        for S in range(32):
            if not S & (S << 1):
                g[S.bit_count()] += f[63^S]
        out.append(g)
    return out

def disc(g):
    d,c,b,a = g
    return b*b*c*c-4*a*c**3-4*b**3*d-27*a*a*d*d+18*a*b*c*d

def differences(v):
    out = []
    while v:
        out.append(v[0])
        v = [b-a for a,b in zip(v,v[1:])]
    return out

tables = [[] for _ in range(5)]
for q in range(2,3+4*Q):
    A = flagrows(q)
    values = []
    for m in range(3,4+4*M):
        g = [sum(C(m,k)*A[k][j] for k in range(7)) for j in range(4)]
        values.append(g+[disc(g)])
    if q==2:
        example = values[0]
        print("flag-derived cubic and Delta, q=2,m=3:",example,flush=True)
    for k in range(5):
        tables[k].append(differences([row[k] for row in values]))

for label,table in zip(("gamma0","gamma1","gamma2","gamma3","Delta"),tables):
    coeff = {(i,j):c for j,col in enumerate(zip(*table))
             for i,c in enumerate(differences(list(col))) if c}
    print(label,"Newton bidegrees",(max(i for i,j in coeff),max(j for i,j in coeff)),
          "strictly positive",sum(z>0 for z in coeff.values()),
          "negative",sum(z<0 for z in coeff.values()),
          "least nonzero",min(coeff.values()),"constant",coeff[0,0],flush=True)

# Check the representative directly by incidence inversion, independent of
# flag h-vectors and of the augmented Chow recurrence.
q,m = 2,3
ts = [L for L in types if L[1]+L[2]<=m] + [(3,0,m)]
r = [rank(L) for L in ts[:-1]] + [7]
n = len(ts)
Z = [[count(q,ts[t],ts[l]) if l<n-1 else int(t==l) for l in range(n)] for t in range(n)]
mu = [[0]*n for _ in range(n)]
for t in range(n):
    mu[t][t] = 1
    for l in range(t):
        mu[t][l] = -sum(Z[t][k]*mu[k][l] for k in range(l,t))
for x in (0,2,3,4,5,6,7):
    h = [1]
    for t in range(1,n):
        total = 0
        for l in range(t):
            cr = sum(Z[t][k]*mu[k][l]*x**(r[k]-r[l]) for k in range(l,t+1))
            total += h[l]*(-1)**(r[t]-r[l])*cr
        assert total%(x-1)==0
        h.append(total//(x-1))
    assert h[-1] == sum(example[j]*x**j*(1+x)**(6-2*j) for j in range(4))
print("Definition-level check passed; numbers of flats by rank:",
      [sum(z for z,d in zip(Z[-1],r) if d==j) for j in range(8)])
print("H* coefficients (ascending):",
      [sum(example[j]*C(6-2*j,k-j) for j in range(4)) for k in range(7)])
```
