```python
from fractions import Fraction
from functools import cache
from itertools import product
from math import comb, factorial
from time import monotonic

def attach(shape, h, w, overlap):
    lam, mu = shape
    assert overlap <= min(w, lam[0] - mu[0])
    holes = tuple(lam[0] + h - overlap - i for i in range(h))
    return tuple(x + w for x in holes) + lam, holes + mu

def pf(A):
    n = len(A)
    if not n:
        return 1
    sign = prev = 1
    for i in range(0, n - 2, 2):
        j = i + 1
        if not A[i][j]:
            k = next((k for k in range(j+1, n) if A[i][k]), None)
            if k is None:
                return 0
            A[j], A[k] = A[k], A[j]
            for row in A:
                row[j], row[k] = row[k], row[j]
            sign = -sign
        pivot = A[i][j]
        for u in range(j+1, n):
            for v in range(u+1, n):
                x = (pivot*A[u][v] - A[i][u]*A[j][v] + A[i][v]*A[j][u]) // prev
                A[u][v], A[v][u] = x, -x
        prev = pivot
    return sign*A[-2][-1]

@cache
def paths(dx, dy):
    return comb(dx + dy, dx) if min(dx, dy) >= 0 else 0

@cache
def omega(lam, mu, t):
    if not t:
        return 0
    n = len(lam)
    p = sum(x > 0 for x in mu)
    # Row j ends at (lam[j], t-1+j). Fixed starts are (mu[i], i).
    # At x=0 a free start must step east first, at a distinct height.
    H = [[paths(x-mu[i], t-1+j-i) for j,x in enumerate(lam)] for i in range(p)]
    Q = [[0]*n for _ in range(n)]
    if p < n:
        prefix = [0]*n
        for y in range(p, t+n-1):
            F = [paths(x-1, t-1+j-y) for j,x in enumerate(lam)]
            for j in range(n):
                for k in range(j+1, n):
                    Q[j][k] += prefix[j]*F[k] - prefix[k]*F[j]
            prefix = [u+v for u,v in zip(prefix,F)]
        if (n-p) % 2:
            H.append(prefix)
    h = len(H)
    A = [[0]*(n+h) for _ in range(n+h)]
    for i,row in enumerate(H):
        for j,x in enumerate(row):
            A[i][h+j], A[h+j][i] = x, -x
    for j in range(n):
        for k in range(j+1,n):
            A[h+j][h+k], A[h+k][h+j] = Q[j][k], -Q[j][k]
    return (-1)**(h*(h-1)//2) * pf(A)

def canonical(lam, mu):
    shift = max(0, min(mu)-1)
    return tuple(x-shift for x in lam), tuple(x-shift for x in mu)

def ideal_count(lam, mu):
    dp = {lam[0]+1: 1}
    for lo,hi in zip(mu,lam):
        dp = {v:sum(a for u,a in dp.items() if u>v or u==v==0)
              for v in range(lo,hi+1)}
    return sum(dp.values())

def monomials(values):
    m = len(values)-1
    c = []
    while values:
        c.append(values[0])
        values = [b-a for a,b in zip(values, values[1:])]
    P, scale = [c[m]], 1
    for k in reversed(range(m)):
        scale *= k+1
        P = [scale*c[k]-k*P[0]] + [a-k*b for a,b in zip(P,P[1:])] + [P[-1]]
    return P, c  # P represents m! times the polynomial

def test(shape, heights):
    lam,mu = shape
    assert all(x>y for x,y in zip(lam,lam[1:]))
    assert all(x>y or x==y==0 for x,y in zip(mu,mu[1:]))
    r, n, m = len(heights), len(lam), sum(lam)-sum(mu)
    cuts = [sum(heights[:i+1]) for i in range(r)]
    terms = []
    for mask in range(1<<r):
        boundaries = [0]+[v for i,v in enumerate(cuts) if mask>>i & 1]+[n]
        segs = [canonical(lam[i:j],mu[i:j]) for i,j in zip(boundaries,boundaries[1:])]
        terms.append(((-1)**(r-mask.bit_count()), segs))
    O, V = [0], [0]
    for t in range(1,m+1):
        v = 0
        for sign,segs in terms:
            z = 1
            for top,bot in segs:
                z *= omega(top,bot,t)
            v += sign*z
        V.append(v)
        O.append(omega(lam,mu,t))
        assert v >= 0
    assert O[1] == 1 and O[2] == ideal_count(lam,mu) and V[1] == 0
    P,c = monomials(O)
    L = Fraction(P[1],factorial(m))
    signed = (-1)**r * sum(Fraction((-1)**(t-1)*comb(m,t)*V[t],t) for t in range(1,m+1))
    assert signed == L and P[0] == 0 and P[-1] > 0
    bad = [i for i in range(1,m+1) if P[i] <= 0]
    if bad:
        print("NONPOSITIVE", shape, bad, [Fraction(P[i],factorial(m)) for i in bad],
              "Newton coefficients", c, flush=True)
    return L,m,len(bad),O[2],V[2]

start = monotonic()
for N,f,h in [(8,2,1),(10,3,1),(14,5,2)]:
    lam = tuple(range(N,f,-1))
    cap = lam, tuple(range(f,0,-1)) + (0,)*(len(lam)-f)
    D = {}
    for a,b in product((2,3),repeat=2):
        row = []
        for w in range(max(a,b),7):
            shape = attach(attach(cap,h,w,b),2,5,a)
            res = test(shape,[2,h])
            D[a,b,w] = (res,shape)
            row.append(res[0])
        ratio = D[a,b,a+b-1][0][0]/D[a,b,a+b][0][0]
        print("cap",N,"(upper,lower)",(a,b),"L by increasing w:",*map(str,row),
              "one-shared/disjoint",ratio,flush=True)
    key = min(D,key=lambda k:D[k][0][0])
    print("CAP SUMMARY",N,"cases",len(D),"degrees",sum(v[0][1] for v in D.values()),
          "nonpositive",sum(v[0][2] for v in D.values()),"minimum",key,D[key],
          "seconds",round(monotonic()-start,1),flush=True)

for r in (2,3,4):
    D = {}
    for word in product((2,3),repeat=r):
        shape = (8,6,5,3,1), (0,)*5
        for s in word:  # bottom to top
            shape = attach(shape,2,5,s)
        D[word] = test(shape,[2]*r)
    key = min(D,key=lambda k:D[k][0])
    mx = max(D,key=lambda k:D[k][0])
    edges = [(D[w][0],D[w[:i]+(3,)+w[i+1:]][0])
             for w in D for i in range(r) if w[i]==2]
    print("STACK SUMMARY",r,"cases",len(D),"degrees",sum(v[1] for v in D.values()),
          "nonpositive",sum(v[2] for v in D.values()),"minimum",key,D[key],"maximum",mx,D[mx][0],
          "2->3 decreases/ties/increases",tuple(sum(s*(y-x)>0 if s else x==y for x,y in edges)
                                                for s in (-1,0,1)),
          "seconds",round(monotonic()-start,1),flush=True)
```
