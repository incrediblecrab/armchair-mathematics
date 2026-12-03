```python
import tempfile, pathlib, importlib.util, shutil
work = pathlib.Path(tempfile.mkdtemp(prefix="deg8197-"))
print("workspace:", work, flush=True)
print("optional arithmetic backends:",
      {s: importlib.util.find_spec(s) is not None
       for s in ("flint", "fpylll", "gmpy2", "numba")},
      "compilers:", [s for s in ("g++", "clang++") if shutil.which(s)], flush=True)

src = r'''
from math import comb
from functools import lru_cache
from collections import defaultdict, Counter
from itertools import product
import numpy as np
from sympy import primerange

n = 8197
primes = list(reversed(list(primerange(4099,8198))))
def stride(m,p):
    return [s for s in range(1<<(m+1))
            if not sum((-1)**i * comb(m,i) for i in range(m+1) if s>>i&1)%p]
A = stride(12,683)
B = stride(7,1171)
assert len(A)==46 and len(B)==16
assert all(all((s>>i&1)==(s>>(7-i)&1) for i in range(4)) for s in B)

def tail(t):
    return 42*t,42*t

def feasible(L,R,d):
    t = L>>1&1
    def val(k,a,b):
        if k<=d: return L>>k&1
        if n-k<=d: return R>>(n-k)&1
        if 4096<=k<=4101: return (a,b)[k%2]
        return None
    if any((L^R)>>k&1 for k in (0,1171,2342,3513) if k<=d):
        return False
    for a,b in product(range(2),repeat=2):
        if any(val(k,a,b)!=(a,b)[k%2] for k in range(4096,4102)):
            continue
        for h in (0,1):
            known = [(i,val(h+683*i,a,b)) for i in range(13)]
            mask = sum(1<<i for i,v in known if v is not None)
            want = sum(1<<i for i,v in known if v==1)
            if not any(s&mask==want for s in A): break
        else: return True
    return False

def rows(p):
    d=n-p
    w=[1]
    for k in range(d):
        w.append((-w[-1]*(d-k)*pow(k+1,-1,p))%p)
    return [[v*pow(d-2*k,j,p)%p for k,v in enumerate(w)] for j in range(4)]

def dot(bits,w):
    s=0
    while bits:
        b=bits&-bits
        s+=w[b.bit_length()-1]
        bits-=b
    return s

def signed_half(u,v,p):
    x=np.array([0],np.int32)
    y=x.copy()
    mask=x.copy()
    pos=x.copy()
    for i,(a,b) in enumerate(zip(u,v)):
        x=np.concatenate((x,(x+a)%p,(x-a)%p))
        y=np.concatenate((y,(y+b)%p,(y-b)%p))
        mask=np.concatenate((mask,mask|(1<<i),mask|(1<<i)))
        pos=np.concatenate((pos,pos|(1<<i),pos))
    return x,y,mask,pos

def matcher(u,v,p):
    s=len(u)//2
    x,y,m,z=signed_half(u[:s],v[:s],p)
    key=x*p+y
    order=np.argsort(key,kind="stable")
    key,m,z=key[order],m[order],z[order]
    x,y,M,Z=signed_half(u[s:],v[s:],p)
    def lookup(a,b):
        tar=((a-x)%p)*p+((b-y)%p)
        ix=np.searchsorted(key,tar)
        ok=np.flatnonzero(key[np.minimum(ix,len(key)-1)]==tar)
        for j in ok:
            i=ix[j]
            while i<len(key) and key[i]==tar[j]:
                yield (int(m[i]) | (int(M[j])<<s),
                       int(z[i]) | (int(Z[j])<<s))
                i+=1
    return lookup

landmarks = sorted({min(k,n-k) for h in (0,1) for k in range(h,n+1,683)}
                   | {0,1171,2342,3513,4096,4097,4098})
def extend(states,prev,p):
    d=n-p
    start=prev+1
    g=d-prev
    W=rows(p)
    u=[w[start:] for w in W]
    Y=matcher(u[0],u[2],p)
    X=matcher(u[1],u[3],p)
    ycache={}
    xcache={}
    out=[]
    need=any(start<=k<=d for k in landmarks)
    allbits=(1<<g)-1
    for L,R in states:
        sy=tuple((dot(R,W[j])-dot(L,W[j]))%p for j in (0,2))
        sx=tuple((-dot(L,W[j])-dot(R,W[j])-sum(u[j]))%p for j in (1,3))
        if sy not in ycache:
            D=defaultdict(list)
            for m,z in Y(*sy): D[allbits^m].append((z,m^z))
            ycache[sy]=D
        if sx not in xcache:
            xcache[sx]=list(X(*sx))
        D=ycache[sy]
        for m,z in xcache[sx]:
            for yl,yr in D.get(m,()):
                l=L|((z|yl)<<start)
                r=R|((z|yr)<<start)
                if not need or feasible(l,r,d):
                    out.append((l,r))
    return out

def save(path,states,p):
    import pickle
    with open(path,"wb") as f: pickle.dump((p,states),f)
def load(path):
    import pickle
    with open(path,"rb") as f: return pickle.load(f)
'''
(work/"sieve.py").write_text(src)
import sys, time
sys.path.insert(0,str(work))
import sieve as s
states=[s.tail(t) for t in (0,1)]
p0=8191
assert all(s.feasible(*lr,6) for lr in states)
for p in s.primes[1:]:
    g=p0-p
    if g>24: break
    tic=time.monotonic()
    states=s.extend(states,s.n-p0,p)
    p0=p
    print("p, depth, states by t, seconds:",p,s.n-p,
          dict(s.Counter(l>>1&1 for l,r in states)),round(time.monotonic()-tic,2),flush=True)
    s.save(work/"frontier.pkl",states,p)
print("checkpoint:",p0,"next:",p,flush=True)
```
