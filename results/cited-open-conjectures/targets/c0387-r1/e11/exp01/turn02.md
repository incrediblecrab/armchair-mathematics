```python
from collections import Counter
from functools import cache, cmp_to_key
from math import comb, gcd
import numpy as np

# Independent enumeration: a convex polygon is determined up to translation by
# its cyclically sorted edge vectors. Total positive and negative x-increments
# both equal its width; likewise for y and height.
dirs = [(a,b) for a in range(-4,5) for b in range(-4,5) if gcd(a,b)==1]
def angle(p,q):
    h = lambda a,b: int(b<0 or (b==0 and a<0))
    return h(*p)-h(*q) or q[0]*p[1]-p[0]*q[1]
dirs.sort(key=cmp_to_key(angle))
cost = [(max(a,0),max(-a,0),max(b,0),max(-b,0)) for a,b in dirs]

@cache
def ways(i,A,B,C,D):
    if i == len(dirs):
        return int(not (A or B or C or D))
    a,b,c,d = cost[i]
    n = 0
    while min(A,B,C,D)>=0:
        n += ways(i+1,A,B,C,D)
        A,B,C,D = A-a,B-b,C-c,D-d
    return n

@cache
def bez(a,b):
    return next((u,v) for u in range(-4,5) for v in range(-4,5) if u*a+v*b==1)

def key(P):
    keys = []
    for direction in (1,-1):
        for i,(X,Y) in enumerate(P):
            pts = [(P[(i+j*direction)%len(P)][0]-X,P[(i+j*direction)%len(P)][1]-Y)
                   for j in range(len(P))]
            a,b = pts[1]
            g = gcd(a,b)
            a,b = a//g,b//g
            u,v = bez(a,b)
            T = [(u*x+v*y,direction*(a*y-b*x)) for x,y in pts]
            shear = T[-1][0]//T[-1][1]
            keys.append(tuple((x-shear*y,y) for x,y in T))
    return min(keys)

polys = {}
def emit(i,A,B,C,D,edges):
    if i == len(dirs):
        if len(edges)>=3:
            pts = []
            x=y=0
            for a,b in edges:
                pts.append((x,y))
                x,y = x+a,y+b
            assert (x,y)==(0,0)
            X,Y = min(x for x,y in pts),min(y for x,y in pts)
            P = tuple((x-X,y-Y) for x,y in pts)
            polys.setdefault(key(P),P)
        return
    a,b,c,d = cost[i]
    u,v = dirs[i]
    k = 0
    while min(A,B,C,D)>=0:
        if ways(i+1,A,B,C,D):
            emit(i+1,A,B,C,D,edges+([(k*u,k*v)] if k else []))
        k += 1
        A,B,C,D = A-a,B-b,C-c,D-d

for width in range(1,5):
    for height in range(1,5):
        emit(0,width,width,height,height,[])
assert len(polys)==1517
print("Independent edge-vector enumeration:",len(polys),"classes",flush=True)

# Sturm test on Gamma itself. Each negative root gives a reciprocal pair of
# negative roots of h*, with the remaining degree supplied by (1+t).
def primitive(f):
    g = gcd(*f)
    return [v//g for v in f] if g>1 else f
def negrem(f,g):
    f = f[:]
    while len(f)>=len(g):
        a,b = f[-1],g[-1]
        k = len(f)-len(g)
        f = [abs(b)*v for v in f]
        a *= 1 if b>0 else -1
        for j,v in enumerate(g):
            f[k+j] -= a*v
        while f and f[-1]==0:
            f.pop()
        if f:
            f = primitive(f)
    return [-v for v in f]
def variations(values):
    sig = [v>0 for v in values if v]
    return sum(a!=b for a,b in zip(sig,sig[1:]))
@cache
def sturm(g):
    f = list(g)
    while f[-1]==0:
        f.pop()
    if len(f)==1:
        return 0,0
    seq = [f,primitive([i*f[i] for i in range(1,len(f))])]
    while True:
        p = negrem(seq[-2],seq[-1])
        if not p:
            break
        seq.append(p)
    distinct = len(f)-len(seq[-1])
    negative = variations([p[-1]*(-1)**(len(p)-1) for p in seq])-variations([p[0] for p in seq])
    return distinct,negative

def count_factory(F,w,h):
    U,V,W = np.array(F,dtype=np.int64).T
    slacks,weights = {},{}
    def count(k,c):
        if k not in slacks:
            X,Y = np.mgrid[:k*w+1,:k*h+1]
            S = k*W[:,None]-U[:,None]*X.ravel()-V[:,None]*Y.ravel()
            slacks[k] = S[:,(S>=0).all(axis=0)]
        S = slacks[k]
        acc = None
        for i,e in enumerate(c):
            if e==1:
                continue
            t = (k,i,e)
            if t not in weights:
                weights[t] = choose[e-1][S[i]]
            v = weights[t]
            acc = v if acc is None else acc*v
        return S.shape[1] if acc is None else int(acc.sum())
    return count

choose = [np.array([comb(z+e,e) for z in range(321)],dtype=object) for e in range(19)]
counts = Counter()
zeros,exceptions = [],[]
spectra = set()
deficit = Counter()
for P in polys.values():
    F = []
    boundary = area = 0
    for (x,y),(X,Y) in zip(P,P[1:]+P[:1]):
        d = gcd(X-x,Y-y)
        u,v = (Y-y)//d,(x-X)//d
        boundary += d
        area += x*Y-y*X
        F.append((u,v,u*x+v*y))
    I = (area-boundary+2)//2
    if boundary==3 and I:
        continue
    w,h = max(x for x,y in P),max(y for x,y in P)
    count = count_factory(F,w,h)
    for r in range(1,5):
        for x in range(1,r*w):
            for y in range(1,r*h):
                c = tuple(r*b-u*x-v*y for u,v,b in F)
                D = 2+sum(c)-len(c)
                if min(c)<1 or D>20:
                    continue
                s = D+1-r
                L = [1]+[count(k,c) for k in range(1,s//2+1)]
                g = []
                for i in range(len(L)):
                    hi = sum((-1)**j*comb(D+1,j)*L[i-j] for j in range(i+1))
                    g.append(hi-sum(v*comb(s-2*j,i-j) for j,v in enumerate(g)))
                g = tuple(g)
                spectra.add((s,g))
                n,neg = sturm(g)
                counts["parameters"] += 1
                counts["negative gamma"] += min(g)<0
                counts["all roots of Gamma negative real"] += n==neg
                deficit[n-neg] += 1
                if n!=neg and len(exceptions)<2:
                    exceptions.append((P,r,(x,y),c,D,s,g,n,neg))
                if 0 in g:
                    zeros.append((P,r,(x,y),c,D,s,g))
assert counts["parameters"]==23017
print("Sign results:",dict(counts))
print("Distinct (degree of h*, gamma vector):",len(spectra))
print("Distinct roots of Gamma not on negative real axis, histogram:",sorted(deficit.items()))
print("Non-real-rooted examples, if any:",exceptions)
print("All parameters with a zero gamma entry (B,r,m,c,D,s,gamma):")
for row in zeros:
    print(row)
```
