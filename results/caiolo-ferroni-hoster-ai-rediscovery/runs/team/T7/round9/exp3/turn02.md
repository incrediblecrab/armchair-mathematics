```python
from functools import lru_cache
from itertools import accumulate, combinations_with_replacement
from math import comb, factorial
import sympy as sp

@lru_cache(None)
def gauss(n,k,q):
    if k < 0 or k > n:
        return 0
    if k in (0,n):
        return 1
    return gauss(n-1,k-1,q) + q**k*gauss(n-1,k,q)

def gamma(a,b,q,s):
    R = a+b-1
    states = sorted((i+j-h,h,i,j) for h in (0,1)
                    for i in range(h,a+h) for j in range(h,b+h)
                    if (h,i,j)!=(1,1,1))
    F = {}
    for r,h,I,J in states:
        if not r:
            F[r,h,I,J] = [1]
            continue
        diff = [0]*(r+2)
        H = [0]*(r+1) if r==R else None
        for (u,k,i,j), f in F.items():
            if u>=r or k>h or i-k>I-h or j-k>J-h:
                continue
            d = r-u
            w = (-1)**d * gauss(I-h,i-k,q)*gauss(J-h,j-k,s)
            if k<h:
                w *= q**i*s**j
            for l,c in enumerate(f):
                v = w*c
                diff[l] -= v
                diff[l+d+1] += v
                if H is not None:
                    H[l+d] += v
        f = list(accumulate(diff[:-1]))
        F[r,h,I,J] = f
        if H is not None:
            H = [x+y for x,y in zip(H,f)]
    assert H.pop()==0 and H==H[::-1]
    G = []
    for k in range((R-1)//2+1):
        v = H[k]
        G.append(v)
        for l in range(R-2*k):
            H[k+l] -= v*comb(R-1-2*k,l)
    assert not any(H)
    return G

def interp(values):
    # From values at 0,...,n to integer monomial coefficients.
    row, newton = list(values), []
    for k in range(len(values)):
        c,r = divmod(row[0],factorial(k))
        assert not r
        newton.append(c)
        row = [y-x for x,y in zip(row,row[1:])]
    p = [newton[-1]]
    for k in range(len(values)-2,-1,-1):
        p = [newton[k]-k*p[0]]+[x-k*y for x,y in zip(p,p[1:])]+[p[-1]]
    return p

def interp2(grid):
    return list(zip(*[interp(row) for row in zip(*[interp(row) for row in grid])]))

def ev(p,x):
    v=0
    for c in reversed(p):
        v=v*x+c
    return v

def ev2(P,u,v):
    return ev([ev(row,v) for row in P],u)

def counts(P):
    vals = [v for row in P for v in row]
    return (sum(v>0 for v in vals),sum(v<0 for v in vals),sum(v==0 for v in vals))

def chamber(P):
    # Substitute (u,v)=(u,u+w) in the shifted coefficient matrix.
    n,m = len(P)-1,len(P[0])-1
    out = [[0]*(m+1) for _ in range(n+m+1)]
    for i,row in enumerate(P):
        for j,c in enumerate(row):
            if c:
                for k in range(j+1):
                    out[i+j-k][k] += c*comb(j,k)
    return out

@lru_cache(None)
def discriminant(d):
    t = sp.Symbol("t")
    c = sp.symbols("c:"+str(d+1))
    disc = sp.discriminant(sum(v*t**k for k,v in enumerate(c)),t)
    return sp.lambdify(c,disc,modules="math",cse=True)

assert gamma(3,5,2,2)==[8064,191436,468642,85590]
for a,b in combinations_with_replacement(range(3,7),2):
    # Each transition has field degree <= i*(I-i) <= binom(I,2)-binom(i,2).
    # Thus these bounds telescope separately on the two sides.
    n,m = comb(a,2),comb(b,2)
    d = (a+b-2)//2
    pts = [[gamma(a,b,2+i,2+j) for j in range(m+1)] for i in range(n+1)]
    polys = [interp2([[v[k] for v in row] for row in pts]) for k in range(d+1)]
    assert [ev2(P,255,62) for P in polys] == gamma(a,b,257,64)
    disc = discriminant(d)
    N,M = (2*d-2)*n,(2*d-2)*m
    grid = []
    for u in range(N+1):
        rows = [[ev(col,u) for col in zip(*P)] for P in polys]
        grid.append([disc(*(ev(row,v) for row in rows)) for v in range(M+1)])
    D = interp2(grid)
    assert ev2(D,255,62) == disc(*gamma(a,b,257,64))
    print("ranks",a,b,"gamma shifted negative counts",[counts(P)[1] for P in polys],
          "gamma constant and leading at (2,2)",polys[0][0][0],polys[-1][0][0],
          "disc shape", (N+1,M+1),"(positive,negative,zero)",counts(D),
          "disc(2,2) positive",D[0][0]>0, flush=True)
    if counts(D)[1]:
        print("chamber counts (s>=q, q>=s):",
              counts(chamber(D)),counts(chamber(list(zip(*D)))),flush=True)
```
