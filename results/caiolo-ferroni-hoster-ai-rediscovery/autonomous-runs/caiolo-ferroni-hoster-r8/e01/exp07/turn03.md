```python
from itertools import accumulate
from math import comb, gcd, lcm
from functools import reduce
from time import monotonic

# Seek common rational root separators for an entire interval of orders.
# Put u=m-1, n=r-1. Each gamma coefficient has degree at most n in u.
R = 80
ranks = [8] + list(range(19, R+1))
wanted = set(ranks)
samples = {r: [] for r in ranks}
start = monotonic()

def gammas(m):
    c, T = [1], [[1]]
    for r in range(1, R+1):
        a = 1 + (r-1)*m
        c = [a*v+w for v,w in zip(c+[0], [0]+c)]
        delta = [0]*(r+1)
        for k in range(r-1):
            for j,v in enumerate(T[k]):
                w = c[k]*v
                delta[j+1] += w
                delta[j+r-k] -= w
        T.append(list(accumulate(delta))[:r])
        if r not in wanted or m > r+1:
            continue
        h = T[r].copy()
        for k in range(r):
            for j,v in enumerate(T[k]):
                h[j] += c[k]*v
        assert h == h[::-1]
        g = []
        for j in range((r-1)//2+1):
            g.append(h[j]-sum(v*comb(r-1-2*i,j-i) for i,v in enumerate(g)))
        samples[r].append(g)

for m in range(1, R+2):
    gammas(m)

def interpolate(vals):
    a, f = [], 1
    for j in range(len(vals)):
        if j:
            f *= j
        q, rem = divmod(vals[0], f)
        assert not rem
        a.append(q)
        vals = [y-x for x,y in zip(vals, vals[1:])]
    p = [a[-1]]
    for j in range(len(a)-2,-1,-1):
        p = [a[j]-j*p[0]] + [x-j*y for x,y in zip(p,p[1:])] + [p[-1]]
    return p

def bernstein(r):
    # At t=(m-1)/m, the coefficients of (1-t)^n Gamma_{1/(1-t)}
    # in the normalized Bernstein basis are [u^j]Gamma_{1+u}/binom(n,j).
    n = r-1
    a = []
    for vals in zip(*samples[r]):
        p = interpolate(list(vals[:-1]))
        assert sum(v*r**j for j,v in enumerate(p)) == vals[-1]
        a.append(p)
    den = lcm(*(comb(n,j) for j in range(n+1)))
    return [tuple(v*(den//comb(n,j)) for v in row)
            for j,row in enumerate(zip(*a))]

def split(b):
    n = len(b)-1
    L, U = [], []
    for j in range(n+1):
        L.append(tuple(v << (n-j) for v in b[0]))
        U.append(tuple(v << (n-j) for v in b[-1]))
        b = [tuple(x+y for x,y in zip(v,w)) for v,w in zip(b,b[1:])]
    return L, U[::-1]

def sign_at(p, u, s):
    # Sign at z=u/2^s, with d powers of the positive denominator cleared.
    v = p[0]
    for j in range(1,len(p)):
        v = v*u+(p[j] << (s*j))
    return (v>0)-(v<0)

def separators(b,r,bits):
    d = (r-1)//2
    if not all(p[0]>0 and p[-1]>0 for p in b):
        return None
    # Positive rescaling of each row is used for sign checks only.
    pp = []
    for i in [0,len(b)-1,*range(1,len(b)-1)]:
        g = reduce(gcd,b[i])
        pp.append([v//g for v in reversed(b[i])])
    points, goal = [], -1
    for e in range(-r-3, 18):
        for a in range(1<<bits, 2<<bits):
            u, s = -(a << max(0,e-bits)), max(0,bits-e)
            if all(sign_at(p,u,s)==goal for p in pp):
                points.append((u,s))
                goal = -goal
                if len(points)==d-1:
                    return points
    return None

def certify(b,r,depth=0,cell=0):
    for bits in (2,4) if depth==0 else (3,5):
        points = separators(b,r,bits)
        if points is not None:
            return [(depth,cell,points)]
    if depth==5:
        return None
    l,u = split(b)
    left = certify(l,r,depth+1,2*cell)
    if left is None:
        return None
    right = certify(u,r,depth+1,2*cell+1)
    return None if right is None else left+right

done, unresolved = [], []
for r in ranks:
    cert = certify(bernstein(r),r)
    if cert is None:
        unresolved.append(r)
        print("common-separator test inconclusive at rank",r,flush=True)
    else:
        done.append(r)
        print("rank",r,"all m>=1 certified; dyadic t-cells",len(cert),
              "max depth",max(s[0] for s in cert),flush=True)
        if r in (8,19):
            print("  (depth,cell,interior z=(numerator,denominator exponent)):",
                  cert,flush=True)
    if monotonic()-start>215:
        break
print("certified ranks",done,"inconclusive ranks",unresolved,flush=True)
```
