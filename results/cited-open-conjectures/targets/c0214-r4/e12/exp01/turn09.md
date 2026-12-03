```python
from fractions import Fraction
from functools import lru_cache
from math import comb
from random import Random
from time import monotonic
import numpy as np

def extension(L,M,e,h):
    s=L[0]+e
    return (tuple(range(s+h,s,-1))+(s,s-1)+L[2:],
            tuple(range(s+h-2,s-2,-1))+M)

def trim(a):
    while len(a)>1 and a[-1]==0:
        a.pop()
    return tuple(a)

def add(a,b,sgn=1):
    c=list(a)+[0]*max(0,len(b)-len(a))
    for j,v in enumerate(b):
        c[j]+=sgn*v
    return trim(c)

def mul(a,b):
    c=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        if x:
            for j,y in enumerate(b):
                c[i+j]+=x*y
    return trim(c)

# Polynomial coordinate X=y-1, where a one-cell east extension multiplies
# the marked density by y and a one-cell north extension by x=1-y.
def xp(n): return (0,)*n+((-1)**n,)
def yp(n): return tuple(comb(n,j) for j in range(n+1))

@lru_cache(maxsize=256)
def marked(L,M):
    cells=[(r,c) for r,x in enumerate(L)
           for c in range(r+(M[r] if r<len(M) else 0),r+x)]
    pos={p:i for i,p in enumerate(cells)}
    I=[0]
    for i,(r,c) in enumerate(cells):
        req=sum(1<<pos[p] for p in ((r-1,c),(r,c-1)) if p in pos)
        I += [v|(1<<i) for v in I if v&req==req]
    idx={v:j for j,v in enumerate(I)}
    bit=1<<pos[0,L[0]-1]
    present=np.array([bool(v&bit) for v in I])
    edges=[]
    for i in range(len(cells)):
        b=1<<i
        pairs=[(j,idx[v|b]) for j,v in enumerate(I) if not v&b and v|b in idx]
        edges.append(np.asarray(pairs,dtype=np.intp).T)
    f=np.zeros(len(I),object)
    g=f.copy()
    f[0]=g[-1]=1
    vals=[]
    # F(u,t) counts fillings whose tip has value u in the t-letter
    # alphabet. At t=0, thresholding gives absent * Z * present between
    # a prefix of Z^u and a suffix of Z^(-1-u). No path formula here.
    for u in range(len(cells)+1):
        a=f.copy()
        a[present]=0
        for src,dst in edges:
            g[src]-=g[dst]
            a[dst]+=a[src]
            f[dst]+=f[src]
        vals.append(int(a[present]@g[present]))
    H=[]
    while vals:
        H.append(vals[0])
        vals=[b-a for a,b in zip(vals,vals[1:])]
    assert H.pop()==0
    return trim(H)

def bernstein(H):
    # Unnormalized homogeneous coefficients of y^i*(1-y)^(d-i).
    d=len(H)-1
    return [sum(H[j]*(-1)**j*comb(d-j,i) for j in range(d-i+1))
            for i in range(d+1)]

def area(H):
    return sum((Fraction(a*(-1)**i,i+1) for i,a in enumerate(H)),Fraction())

def prediction(L,M,e,h):
    # The beta-moment kernels suggest a stronger identity for the entire
    # tip density, involving just the old core and the same core with its
    # first row shortened to its tip by enlarging the inner partition.
    T=(L[0]-1,)+M[1:]
    hc,ht=marked(L,M),marked(L,T)
    q=mul(xp(e-1),add((1,),yp(h+1),-1))
    return mul(mul(xp(h),yp(e)),add(ht,mul(q,add(hc,ht,-1))))

def num_ideals(L,M):
    f={L[0]+1:1}
    for i,x in enumerate(L):
        lo=M[i] if i<len(M) else 0
        f={j:sum(v for k,v in f.items() if not j or j<k) for j in range(lo,x+1)}
    return sum(f.values())

ref=((5,4,2,1),(2,))
assert area(marked(*extension(*ref,2,2)))==Fraction(8663,6126120)
print("reference whole-density identity:",
      marked(*extension(*ref,2,2))==prediction(*ref,2,2),flush=True)

rng=Random(129710)
cases=set()
for b in range(3,8):
    parts=[tuple(i for i in range(b-2,0,-1) if m>>(i-1)&1)
           for m in range(1<<(b-2))]
    pool=[((b,b-1)+tail,M) for tail in parts for M in parts
          if len(M)<len(tail)+2 and all(x<=((b,b-1)+tail)[i+1] for i,x in enumerate(M))]
    for L,M in rng.sample(pool,min(45,len(pool))):
        for e,h in ((2,2),(2,5),(5,2),(3,4)):
            cases.add((L,M,e,h))
for L,M in [ref,((8,7,5,4,2,1),(5,4,2)),((9,8,7,5,4,2,1),(7,5,3,2)),
            ((6,5,3,1),()),((7,6,5,2,1),(4,))]:
    for e,h in ((2,8),(8,2),(6,6),(3,9),(9,3)):
        cases.add((L,M,e,h))
cases=sorted(cases,key=lambda q:(q[2]+q[3],q))
# Put width >14 cases first rather than relying on a timeout to reach them.
cases.sort(key=lambda q:q[0][0]+q[2]+q[3]<=14)
start=monotonic()
checked=big=empty=nonnegative=0
nmax=wmax=0
for L,M,e,h in cases:
    la,mu=extension(L,M,e,h)
    if num_ideals(la,mu)>16000:
        continue
    actual=marked(la,mu)
    pred=prediction(L,M,e,h)
    if actual!=pred:
        print("IDENTITY MISMATCH",L,M,e,h,"actual",actual,"predicted",pred,
              "areas",area(actual),area(pred),flush=True)
        break
    checked+=1
    big+=la[0]>14
    empty+=not M
    nonnegative+=min(bernstein(actual))>=0
    wmax=max(wmax,la[0])
    nmax=max(nmax,sum(la)-sum(mu))
    if monotonic()-start>150:
        break
print("whole polynomials matched",checked,"width>14",big,"straight cores",empty,
      "nonnegative homogeneous coefficients",nonnegative,"max width",wmax,
      "max cells",nmax,"seconds",round(monotonic()-start,1),flush=True)
```
