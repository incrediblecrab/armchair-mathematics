```python
import time, hashlib
from fractions import Fraction as F
import numpy as np

# Optimize over the full Walsh span of the actual product dictionary.
# Upper certificates permit arbitrary real coefficients, no rotation ties.
n, d = 15, 7
N = 1 << n
H = np.array([16-2*x.bit_count() for x in range(N)], dtype=np.int64)
target = F(85,32)
scale = 1 << 16

def pins(seq): return [(int(i),-1) for i in seq]
templates = [
    pins(range(7)), pins(range(7,14)),
    pins([0,2,4,7,9,11,14]), pins([0,1,7,8,10,12,14]),
    pins([0,3,7,9,10,11,12]), pins([1,4,6,8,9,12,13]),
    pins([0,1,8,10,12,14])+[(4,13)],
    pins([1,3,7,11,14])+[(4,9),(6,12)],
    pins([0,8,10,14])+[(2,11),(4,13),(6,9)],
    pins([1,7,14])+[(0,10),(3,12),(4,11),(6,9)],
    pins([9,14])+[(0,10),(1,12),(2,8),(3,11),(6,13)],
    pins([14])+[(i,7+(2*i+1)%7) for i in range(6)],
    [(i,7+(3*i)%7) for i in range(7)],
]
rng = np.random.default_rng(814902)
while len(templates)<110:
    p=int(rng.choice([0,0,0,1,1,2,3,4,5,6,7]))
    A=list(map(int,rng.permutation(7))); B=list(map(int,7+rng.permutation(7)))
    t=list(zip(A[:p],B[:p]))
    t+=pins(rng.choice(A[p:]+B[p:]+[14],size=7-p,replace=False).tolist())
    templates.append(t)

def rot(i,r):
    return i if i in (-1,14) else 7*(i//7)+(i%7+r)%7

allowed=np.zeros(N,dtype=bool)
def add(t):
    for r in range(7):
        S=[0]
        for i,j in t:
            p=1<<rot(i,r)
            q=0 if j<0 else 1<<rot(j,r)
            S=[s|v for s in S for v in (p,q)]
        allowed[S]=True

def fw(x):
    u=x.copy()
    for k in range(n):
        v=u.reshape(-1,2,1<<k)
        a=v[:,0].copy()
        v[:,0]+=v[:,1]
        np.subtract(a,v[:,1],out=v[:,1])
    return u

def exact_project(x,keep):
    z=np.rint(scale*x).astype(np.int64)
    assert int(max(abs(z)))*N*N < 2**63
    return fw(fw(z)*keep)  # denominator N*scale

def exact_bounds(x,b):
    # For every admissible f, E[H f]=E[(H+Q)f] <= E|H+Q|.
    # The lower bound is for the bounded-real relaxation ONLY.
    Q=exact_project(x-H,~allowed)
    V=N*scale*H+Q
    assert int(max(abs(V)))*N < 2**63
    ub=F(int(abs(V).sum()),N*N*scale)
    P=exact_project(b,allowed)
    assert int(max(abs(P)))*N*16 < 2**63
    lb=F(int(H@P),N*int(max(abs(P)))) if np.any(P) else F(0)
    assert lb<=ub
    return lb,ub,Q

t=H.astype(float)
tau=5.
start=time.monotonic()
for it,shape in enumerate(templates,1):
    add(shape)
    if it not in (8,13,24,44,74,110): continue
    assert allowed[0] and all(allowed[1<<i] for i in range(n))
    low,high=F(0),F(16)
    digest=None
    for j in range(1,2401):
        # Douglas–Rachford for min E|x| on x=H+missing Walsh span.
        x=H+fw(fw(t-H)*(~allowed))/N
        h=2*x-t
        b=np.clip(h/tau,-1,1)
        t+=1.75*(h-tau*b-x)
        if j in (5,20,60,150,350,700,1400,2400):
            l,u,Q=exact_bounds(x,b)
            low=max(low,l)
            if u<high:
                high=u
                digest=hashlib.sha256(Q.astype('<i8').tobytes()).hexdigest()[:20]
            if high<target or low>=target: break
        if time.monotonic()-start>265:
            break
    print("templates",it,"masks",int(allowed.sum()),"iterations",j,
          "real lower",str(low),"real upper",str(high),
          "interval",(round(float(low),7),round(float(high),7)),
          "excludes Boolean gain",high<target,"dual digest",digest,flush=True)
    if time.monotonic()-start>265: break
```
