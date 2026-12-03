```python
from math import isqrt
from functools import lru_cache

S = 10**20

@lru_cache(maxsize=250000)
def w(p):
    return isqrt(S*S // p)

def randic(k,t,s,c,h):
    n = (k-s-c,s,c)
    d = (k-1,k-1+t,k-1+2*t)
    H = s+2*c+h
    terms = [(n[i]*(n[i]-1),d[i]*d[i]) for i in range(3)]
    terms += [(2*n[i]*n[j],d[i]*d[j]) for i,j in ((0,1),(0,2),(1,2))]
    terms += [(2*t*i*n[i],d[i]*H) for i in (1,2)]
    terms += [(t*h,H*H)]
    lo = sum(m*w(p) for m,p in terms)
    return lo,lo+sum(m for m,p in terms)

def quadratic(k,t,s,gamma):
    # Upper bound on the odd shifted block: ||J||=k, ||sqrt(t)(1_U-1_V)||^2=ts.
    return ((k+gamma)*S+isqrt(((k-gamma)**2+4*t*s)*S*S))//2

def cubic(k,t,s,c,diff,h,odd):
    # Even: the coupling vector is 1_U+1_V, with squared norm s+4c.
    beta = (int(not h) if odd else h+1)
    ns = s if odd else s+4*c
    sm = diff if odd else s+2*c
    def f(z):
        return (z-k*S)*(z*(z-beta*S)-t*ns*S*S)-t*sm**2*S**3
    l,r = k*S,(2*k+4*t+2)*S
    while r-l>1:
        z=(r+l)//2
        if f(z)<=0: l=z
        else: r=z
    return l

def points(k):
    return sorted({x for x in (0,1,2,3,4,isqrt(k),k//16,k//4,k//2,3*k//4,
                                k-isqrt(k),k-3,k-2,k-1,k) if 0<=x<=k})

counts = {}
bad = {}
closest = {}
for k in (3,5,10,20,50,100,500,2000,10**4,10**6,10**9):
    ts = sorted({1,2,3,5,isqrt(k),k//2,k,2*k,k*k,10*k*k})
    for t in ts:
        for s in points(k):
            if not s: continue
            for c in points(k-s):
                diff = s if c else s-2
                if diff<=0: continue
                for clique in (0,1):
                    h = clique*(2*t-1)
                    L,U = randic(k,t,s,c,h)
                    x = cubic(k,t,s,c,diff,h,True)
                    y = cubic(k,t,s,c,diff,h,False)-S
                    q = quadratic(k,t,s,1-clique)
                    M = k*(k-1)+2*t*(s+2*c)+t*h
                    T=(k,t,s,c,diff,clique)
                    if U<x:
                        print("CERTIFIED COUNTEREXAMPLE:",T,L,U,x,x+1,S,flush=True)
                        raise SystemExit
                    if L<=x+1:
                        print("tight enclosure, recompute at higher precision:",T,flush=True)
                    for name,lo,hi in (
                        ("R minus odd quadratic upper bound",L-q-1,U-q),
                        ("m minus lambda1*(1+lambda2)",M*S*S-(x+1)*(y+1),M*S*S-x*y),
                        ("actual gap",L-x-1,U-x)
                    ):
                        key=(name,clique)
                        arr=counts.setdefault(key,[0,0,0])
                        arr[0 if lo>=0 else 1 if hi<0 else 2]+=1
                        if hi<0 and (key not in bad or k+t < sum(bad[key][:2])):
                            bad[key]=T
                        if key not in closest or lo<closest[key][0]:
                            closest[key]=(lo,hi,T)
print("sign counts [certified nonnegative, certified negative, interval straddles zero]")
for key in sorted(counts):
    print(key,counts[key],"smallest failure by k+t:",bad.get(key),
          "least lower bound:",closest[key], "scale", S*S if key[0].startswith("m minus") else S)
```
