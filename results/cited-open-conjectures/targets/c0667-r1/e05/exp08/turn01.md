```python
import os, tempfile, pathlib, sys
for var in ("OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "OMP_NUM_THREADS"):
    os.environ[var] = "1"
work = pathlib.Path(tempfile.mkdtemp(prefix="finite_limb_"))
src = r'''
from functools import lru_cache
from math import comb, isqrt
from bisect import bisect_left, bisect_right
import numpy as np

def heads():
    by = {1: [()]}
    for n in range(2, 11):
        choices = [(s, a) for s in range(1, n) for a in by[s]]
        def parts(rem, j):
            if rem == 0:
                yield ()
                return
            for i in range(j, len(choices)):
                s, a = choices[i]
                if s > rem:
                    break
                for rest in parts(rem-s, i):
                    yield (a,) + rest
        by[n] = sorted(tuple(sorted(p)) for p in parts(n-1, 0))
        assert len(by[n]) == len(set(by[n]))
    return [(n, a) for n in range(5, 11) for a in by[n] if len(a) >= 2]

HEAD = heads()

def handle(a, d):
    assert d >= 0
    for _ in range(d):
        a = (a,)
    return a

def sites(a, p=()):
    if p and a:
        yield p
    for i, c in enumerate(a):
        if not i or c != a[i-1]:
            yield from sites(c, p+(i,))

def tune(w, p, b, t):
    if not p:
        return tuple(sorted(w + ((),)*(b-2*t) + (((),),)*t))
    i = p[0]
    return tuple(sorted(w[:i] + (tune(w[i], p[1:], b, t),) + w[i+1:]))

def join(a, w):
    return tuple(sorted(a + (w,)))

def eigen(a):
    edges = []
    def visit(t, v):
        for u in t:
            j = len(edges)+1
            edges.append((v,j))
            visit(u, j)
    visit(a, 0)
    m = np.zeros((len(edges)+1, len(edges)+1))
    if edges:
        i,j = np.array(edges).T
        m[i,j] = m[j,i] = 1
    return np.linalg.eigvalsh(m)

@lru_cache(maxsize=24000)
def rad(a):
    return float(eigen(a)[-1])

# c[j] is the signed number of j-matchings. P_T(x)=sum c[j] x^(n-2j).
def mul(a,b):
    if a == (1,): return b
    if b == (1,): return a
    z = [0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            z[i+j] += x*y
    return tuple(z)

def minus_u(a,b):
    z=list(a)+(max(0,len(b)+1-len(a)))*[0]
    for j,c in enumerate(b,1): z[j]-=c
    while not z[-1]: z.pop()
    return tuple(z)

@lru_cache(maxsize=32000)
def pd(a):
    p=d=(1,)
    for child in a:
        q,e = pd(child)
        p,d = minus_u(mul(p,q),mul(d,e)),mul(d,q)
    return p,d

S = 1 << 96
def val(c,x):
    a=0
    for b in c: a=a*x+b
    return a

@lru_cache(maxsize=1024)
def ders(p):
    m=len(p)-1
    return [tuple(p[i]*comb(m-i,j) << (96*i) for i in range(m-j+1))
            for j in range(m+1)]

def above(ds,x):
    # Descartes is exact for the shifted real-rooted squared-eigenvalue polynomial.
    prev=1
    k=0
    for d in reversed(ds[:-1]):
        z=val(d,x)
        if z:
            s=1 if z>0 else -1
            k+=(s!=prev)
            prev=s
    return k

def xbox(p,k,seed):
    ds=ders(p)
    c=ds[0]
    x=int(seed*seed*S)
    for _ in range(16):
        f=val(c,x)
        e=val(ds[1],x)
        if not e: break
        dx=f//e
        x-=dx
        if abs(dx)<=1: break
    if x>=0 and above(ds,x-2)>=k and above(ds,x+2)<k:
        lo,hi=x-2,x+2
    else:
        lo,hi=0,(1+sum(abs(a) for a in p))*S
    while hi-lo>1:
        mid=(lo+hi)//2
        if above(ds,mid)>=k: lo=mid
        else: hi=mid
    return isqrt(lo*S),isqrt(hi*S)+1

def gapbox(a):
    p=pd(a)[0]
    ev=eigen(a)
    A,B=xbox(p,1,ev[-1]),xbox(p,2,ev[-2])
    return A[0]-B[1], A[1]-B[0]

def comet(n,k):
    # Path endpoint serves as the outer root, including its k leaves.
    return tuple(sorted(((),)*k+(handle(((),)*k,n-2*k-2),)))

def reference(n):
    gs=[gapbox(comet(n,k)) for k in range((n-2)//2+1)]
    k=min(range(len(gs)),key=lambda i:gs[i][1])
    assert gs[k][1]<min(v[0] for i,v in enumerate(gs) if i!=k)
    return k,gs[k]
'''
(work/"limbs.py").write_text(src)
sys.path.insert(0,str(work))
from limbs import *
import pickle, time, collections
start=time.monotonic()
n=35
k,gr=reference(n)
print("workspace",work,"heads",len(HEAD),"by order",sorted(collections.Counter(h for h,a in HEAD).items()))
print("n, winning k, gap interval numerator (denominator 2^96):",n,k,gr,flush=True)
near=[]
for hA in (17,18):
    hB=n-hA
    strong=sorted((rad(handle(a,hA-s)),i) for i,(s,a) in enumerate(HEAD))
    rs=[e[0] for e in strong]
    trials=0
    for wi,(s,w) in enumerate(HEAD):
        for b in range(2,6):
            W=handle(w,hB-b-s)
            rW=rad(W)
            for site in sites(W):
                for t in range(b//2+1):
                    trials+=1
                    rw=rad(tune(W,site,b,t))
                    tol=2*gr[1]/S+1.e-12
                    lo=bisect_left(rs,max(rw-tol,2.-1.e-12,rW-1.e-12))
                    hi=bisect_right(rs,rw+tol)
                    for r,ai in strong[lo:hi]:
                        near.append((hA,ai,wi,b,site,t,abs(rw-r)))
    print("strong order",hA,"tuned configurations",trials,
          "near pairs cumulative",len(near),"seconds",round(time.monotonic()-start,1),flush=True)
with (work/"near35.pkl").open("wb") as f: pickle.dump(near,f)
print("screen only; counts by t:",sorted(collections.Counter(c[5] for c in near).items()))
```
