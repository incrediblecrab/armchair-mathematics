```python
from functools import lru_cache
from itertools import combinations
from collections import Counter
from fractions import Fraction
from math import comb

@lru_cache(None)
def C(n, k):
    if k < 0:
        return 0
    return comb(n, k) if n >= 0 else (-1)**k * comb(k-1-n, k)

@lru_cache(maxsize=250000)
def pair(L, f, R, g, H):
    total = C(R+g-H, R)
    def term(v):
        return C(L-1+f-v, L-1)*(C(R+g-v, R)+C(R+g-v-1, R)-total)
    if f >= H:
        return sum(term(v) for v in range(H, f+1))
    return -sum(term(v) for v in range(f+1, H))

def cof(A):
    # w_i=(-1)^i Pf(A with index i deleted). A single fraction-free
    # elimination gives one cofactor and triangular equations for the rest.
    n = len(A)
    I = list(range(n))
    w = [0]*n
    steps = []
    prev = sign = 1
    while len(I) > 1:
        pivot = next(((i,j) for i in range(len(I)-1)
                      for j in range(i+1,len(I)) if A[I[i]][I[j]]), None)
        if pivot is None:
            return w
        i,j = pivot
        u,v = I[i],I[j]
        p = A[u][v]
        if (i+j-1)%2:
            sign = -sign
        I = [a for a in I if a!=u and a!=v]
        U,V = A[u],A[v]
        for k,a in enumerate(I):
            for b in I[k+1:]:
                z = (p*A[a][b]-U[a]*V[b]+U[b]*V[a])//prev
                A[a][b], A[b][a] = z,-z
        steps.append((u,v,p,I))
        prev = p
    w[I[0]] = sign*prev
    for u,v,p,I in reversed(steps):
        w[u] = sum(A[v][a]*w[a] for a in I)//p
        w[v] = -sum(A[u][a]*w[a] for a in I)//p
    return w

@lru_cache(None)
def flagbasis(N,H,kind,L,i):
    if kind == 0:
        D = N-L-1
        F = lambda q: -C(N-L-q-i,N-L)
    elif kind == 1:
        D = N+L-1
        F = lambda q: pair(N,-q,L,i,H)
    else:
        D = N-1
        F = lambda q: C(N-q-H,N)
    f = [F(q) for q in range(D+3)]
    f = [a-b for a,b in zip(f,f[1:])]
    h = []
    while f:
        h.append(f[0])
        f = [a-b for a,b in zip(f,f[1:])]
    assert h.pop() == 0
    return tuple(h)

def kernel(la,mu):
    N,s,m = la[0],len(mu),len(la)
    H,odd = s+1,(m-s)%2
    n = s+m-1+odd
    A = [[0]*n for _ in range(n)]
    def put(i,j,z):
        A[i][j],A[j][i] = z,-z
    cols = [(0,u,j) for j,u in enumerate(mu,1)]
    for i in range(1,m):
        a = s+i-1
        cols.append((1,la[i],i))
        for j,u in enumerate(mu,1):
            k = la[i]-u
            put(j-1,a,C(k+i-j,k))
        for j in range(i+1,m):
            put(a,s+j-1,pair(la[i],i,la[j],j,H))
        if odd:
            put(a,n-1,C(la[i]+i-H,la[i]))
    if odd:
        cols.append((2,0,0))
    h = [0]*(2*N)
    for w,col in zip(cof(A),cols,strict=True):
        if w:
            if s*(s+1)//2%2:
                w = -w
            for i,z in enumerate(flagbasis(N,H,*col)):
                h[i] += w*z
    while len(h)>1 and h[-1]==0:
        h.pop()
    d = len(h)-1
    return tuple(sum(h[i]*C(d-i,j-i) for i in range(j+1)) for j in range(d+1))

@lru_cache(None)
def moment(B,p=0,r=0):
    d = len(B)-1
    return sum((Fraction(b,(p+r+d+1)*comb(p+r+d,p+j))
                for j,b in enumerate(B) if b),Fraction())

def connected(la,mu):
    rows = [(i,i+(mu[i] if i<len(mu) else 0),i+L-1) for i,L in enumerate(la)]
    rows = [(i,a,b) for i,a,b in rows if a<=b]
    return bool(rows) and all(j==i+1 and max(a,c)<=min(b,d)
                              for (i,a,b),(j,c,d) in zip(rows,rows[1:]))

def sparse(B):
    return [(j,b) for j,b in enumerate(B) if b]

seed = ((13,12,11,9,8,7,5,4,3,1),(10,6,2))
assert sparse(kernel(*seed)) == list(zip(range(9,16),(2,44,590,2824,590,44,2)))
assert moment(kernel((16,15,14,8,6,5,3,1),(9,8,7)),2,2) == Fraction(389,637408200)
assert moment(kernel((4,3),(2,1))) == Fraction(1,6)

total = Counter()
for N in range(13,25):
    # All self-complementary cuts at widths 13..16; thereafter all
    # three-part cuts, rather than only the 27 near the nominated profile.
    sizes = range(N//2+1) if N<=16 else (3,)
    counts,half = Counter(),Counter()
    best = None
    for s in sizes:
        for mu in combinations(range(N-1,0,-1),s):
            la = tuple(i for i in range(N,0,-1) if i not in mu)
            if any(u>v for u,v in zip(mu,la)):
                continue
            B = kernel(la,mu)
            assert B==B[::-1], (la,mu,B)
            conn = connected(la,mu)
            counts['tested'] += 1
            counts['connected'] += conn
            counts['zero'] += not any(B)
            if bool(any(B))!=conn:
                print("CONNECTIVITY EXCEPTION",la,mu,B,flush=True)
            midpoint = Fraction(sum(B),2**(len(B)-1))
            half[midpoint] += 1
            if min(B)<0:
                print("EXACT ROOT TEST REQUIRED",la,mu,B,midpoint,flush=True)
                raise SystemExit
            if any(B):
                rec = (moment(B),mu)
                if best is None or rec<best:
                    best = rec
    expected = (comb(N,N//2) if N<=16 else comb(N,3)-comb(N,2))
    assert counts['tested']==expected
    total.update(counts)
    print(N,dict(counts),"midpoints",sorted(half.items()),
          "min nonzero linear and inner partition",best,flush=True)
    flagbasis.cache_clear()
    moment.cache_clear()

print("Total complementary cuts",dict(total))
la = tuple(range(24,12,-1))+tuple(range(6,0,-1))
mu = tuple(range(12,6,-1))
B = kernel(la,mu)
print("Largest dilation:",la,mu,"cells",sum(la)-sum(mu),
      "degree",len(B)-1,"nonzero entries",sparse(B),
      "linear",moment(B),"(2,2) moment",moment(B,2,2),flush=True)
```
