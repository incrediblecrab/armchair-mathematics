```python
from functools import lru_cache
from itertools import product
from math import comb
import numpy as np

@lru_cache(None)
def gaussian(a, b, q):
    if b < 0 or b > a:
        return 0
    if b == 0 or b == a:
        return 1
    return gaussian(a-1, b-1, q) + q**b * gaussian(a-1, b, q)

def lattice(q, m, n):
    pencils = n is not None
    c = 3 if pencils else 2
    projections = list(product(range(3), repeat=2)) if pencils else [(k,) for k in range(min(m,6)+1)]
    zero = (0,)*len(projections[0])
    states = [(0,zero)] + sorted(
        [(d,u) for u in projections if sum(u) for d in range(c+1) if d+sum(u)<7],
        key=lambda s: s[0]+sum(s[1]))
    ranks = [d+sum(u) for d,u in states] + [7]
    N = len(ranks)
    Z = [[0]*N for _ in ranks]
    for i,(d,u) in enumerate(states):
        Z[i][i] = Z[i][-1] = 1
        for j in range(i+1,N-1):
            e,v = states[j]
            if e < d or any(b<a for a,b in zip(u,v)):
                continue
            if pencils:
                ways = (m if (u[0],v[0])==(0,1) else 1)*(n if (u[1],v[1])==(0,1) else 1)
            else:
                ways = comb(m-u[0],v[0]-u[0])
            Z[i][j] = ways * gaussian(c-d,e-d,q) * q**((c-e)*(sum(v)-sum(u)))
    Z[-1][-1] = 1
    return ranks,Z

def gamma(q,m,n=None,check=False):
    ranks,Z = lattice(q,m,n)
    groups = [[i for i,r in enumerate(ranks) if r==j] for j in range(7)]
    dp = [[1]]
    flags = [1]
    for mask in range(1,64):
        r = mask.bit_length()
        prev = mask ^ (1<<(r-1))
        v = [sum(a*Z[i][j] for i,a in zip(groups[prev.bit_length()],dp[prev]))
             for j in groups[r]]
        dp.append(v)
        flags.append(sum(v))
    for k in range(6):
        for mask in range(64):
            if mask & (1<<k):
                flags[mask] -= flags[mask^(1<<k)]
    g = [0]*4
    for s in range(32):
        if not (s & (s<<1)):
            g[s.bit_count()] += flags[63^s]
    if check:
        # Independent calculation: aggregate incidence rows by upper-flat type.
        N = len(ranks)
        M = [[0]*N for _ in ranks]
        for i in reversed(range(N)):
            M[i][i] = 1
            for j in range(i+1,N):
                M[i][j] = -sum(Z[i][k]*M[k][j] for k in range(i+1,j+1))
        for x in (-3,-2,-1,0,2,3,4):
            h = [0]*(N-1)+[1]
            for i in reversed(range(N-1)):
                for j in range(i+1,N):
                    rev = sum(M[i][k]*x**(ranks[k]-ranks[i])*Z[k][j] for k in range(i,j+1))
                    v,rem = divmod((-1)**(ranks[j]-ranks[i])*rev,x-1)
                    assert rem==0
                    h[i] += v*h[j]
            assert h[0] == sum(a*x**k*(1+x)**(6-2*k) for k,a in enumerate(g))
    return tuple(g)

def disc(g):
    a,b,c,d = g
    return b*b*c*c - 4*a*c**3 - 4*d*b**3 - 27*a*a*d*d + 18*a*b*c*d

def differences(v):
    out = []
    while v:
        out.append(v[0])
        v = [b-a for a,b in zip(v,v[1:])]
    return out

@lru_cache(None)
def pencil_fit(q):
    u,v,w = gamma(q,2,2),gamma(q,2,3),gamma(q,3,3)
    return [(a,b-a,c-2*b+a) for a,b,c in zip(u,v,w)]

def pencil(q,m,n):
    i,j = m-2,n-2
    return tuple(a+b*(i+j)+c*i*j for a,b,c in pencil_fit(q))

@lru_cache(None)
def plane_fit(q):
    return [differences(list(v)) for v in zip(*(gamma(q,m) for m in range(5,12)))]

def plane(q,m):
    return tuple(sum(a*comb(m-5,i) for i,a in enumerate(v)) for v in plane_fit(q))

def certify(name,shape,func):
    A = np.empty(shape,dtype=object)
    for idx in np.ndindex(shape):
        A[idx] = disc(func(*idx))
    rawbad = [idx for idx in np.ndindex(shape) if A[idx]<=0]
    for axis in range(len(shape)):
        U = np.moveaxis(A,axis,0)
        D = U.copy()
        for i in range(len(U)):
            U[i] = D[0]
            D = D[1:]-D[:-1]
    neg = [idx for idx in np.ndindex(shape) if A[idx]<0]
    nz = [idx for idx in np.ndindex(shape) if A[idx]]
    print(name, "D(origin)",A.flat[0], "Newton degrees",
          tuple(max(t[k] for t in nz) for k in range(len(shape))),
          "positive/zero/negative",(len(nz)-len(neg),A.size-len(nz),len(neg)),
          "first negative Newton index/value", (neg[0],A[neg[0]]) if neg else None,
          "first nonpositive grid index",rawbad[:1],flush=True)

for q,m,n in [(2,2,3),(3,3,4),(2,5,None),(3,12,None)]:
    g = gamma(q,m,n,True)
    assert g == (plane(q,m) if n is None else pencil(q,m,n))
    print("definition-checked", (q,m,n), "gamma",g,"disc",disc(g),flush=True)

# Along a flag the q-powers from projection increases have degree <= c*max(rk U).
# The Gaussian factors contribute <= binom(c,2) in total over all d-increases.
# Thus gamma has q-degree <=15 for pencils and <=13 for truncated planes.
# The discriminant is homogeneous quartic in gamma.
certify("pencil boundary p=2+i,m=2,n=p+1",(65,),lambda i:pencil(2+i,2,3+i))
certify("pencil box p=2+i,m=2+j,n=2+k",(61,5,5),lambda i,j,k:pencil(2+i,2+j,2+k))
certify("plane box q=2+i,m=5+j",(53,25),lambda i,j:plane(2+i,5+j))
```
