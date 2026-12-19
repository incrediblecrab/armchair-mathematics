```python
from pathlib import Path
import tempfile
work = Path(tempfile.mkdtemp(prefix="schett_gap_"))
src = r'''
from functools import lru_cache
from math import comb, log
from itertools import product
import numpy as np

@lru_cache(None)
def grid(h):
    return tuple(np.array(v, dtype=np.intp) for v in zip(*(
        (i,j,h-i-j) for i in range(h+1) for j in range(h-i+1))))

def ix(h,i,j):
    return i*(2*h+3-i)//2+j

def initial():
    return np.array([1],dtype=object)

def bin0(n,k):
    return comb(n,k) if 0 <= k <= n else 0

def insert(f,n,r):
    # For A/x=1+U1, U1=s1(1+U2)(1+U3), and cyclically.
    # Good inversion: determinant = 1-v1*v2-v1*v3-v2*v3-2*v1*v2*v3,
    # where vl=Ul/(1+Ul). i,j,k count the three kinds of binary expansions.
    h=n//2
    s=n%2
    H=(n+r)//2
    out=np.zeros((H+1)*(H+2)//2,dtype=object)
    tabs={}
    for parity in {s,1-s}:
        for i in range(r+1):
            t=[bin0(2*l+parity+r-i,i) for l in range(h+1)]
            v=[bin0(2*l+parity+r-i-1,i-1) for l in range(h+1)]
            tabs[parity,i]=(t,v,max(t))
    def arrays(par,i,obj):
        key=par,i,obj
        if key not in tables:
            dt=object if obj else np.int64
            tables[key]=tuple(np.array(a,dtype=dt) for a in tabs[par,i][:2])
        return tables[key]
    tables={}
    for i in range(r+1):
        for j in range(r+1-i):
            k=r-i-j
            da=(1-s+r)//2-i
            db=(s+r)//2-j
            dc=(s+r)//2-k
            L,M,Q=max(0,-da),max(0,-db),max(0,-dc)
            g=h-L-M-Q
            if g<0:
                continue
            I,J,K=grid(g)
            I,J,K=I+L,J+M,K+Q
            obj=6*tabs[1-s,i][2]*tabs[s,j][2]*tabs[s,k][2]>=2**63
            a,ap=(ar[I] for ar in arrays(1-s,i,obj))
            b,bp=(ar[J] for ar in arrays(s,j,obj))
            c,cp=(ar[K] for ar in arrays(s,k,obj))
            w=(a*b-ap*bp)*c-(a*bp+ap*b+2*ap*bp)*cp
            out[ix(H,I+da,J+db)] += f[ix(h,I,J)]*w
    return out

def profile(p):
    n=0
    f=initial()
    for r in p:
        f=insert(f,n,r)
        n+=r
    return f

def gamma(row):
    d=len(row)-1
    assert row==row[::-1]
    a=[]
    for k in range(d//2+1):
        a.append(row[k]-sum(c*comb(d-2*j,k-j) for j,c in enumerate(a)))
    while a and not a[-1]:
        a.pop()
    assert all(c>=0 for c in a)
    return a

def counts(p):
    n=0
    v=1
    for r in p:
        v*=comb(n+2*r+1,r)*(n+1)//(n+2*r+1)
        n+=r
    return v

def trees(p):
    # Independent forward enumeration: append a leaf bearing the next
    # prescribed label as rightmost child, deduplicating equal plane trees.
    ts={(0,())}
    def add(t,l):
        a,kids=t
        yield a,kids+((l,()),)
        for j,k in enumerate(kids):
            for m in add(k,l):
                yield a,kids[:j]+(m,)+kids[j+1:]
    for l,r in enumerate(p,1):
        for _ in range(r):
            ts={q for t in ts for q in add(t,l)}
    def stat(t,l):
        out=[0,0]
        if len(t[1])%2==0:
            out[l]=1
        for k in t[1]:
            a,b=stat(k,1-l)
            out[0]+=a
            out[1]+=b
        return out
    h=sum(p)//2
    f=np.zeros((h+1)*(h+2)//2,dtype=object)
    for t in ts:
        a,b=stat(t,0)
        f[ix(h,a//2,b//2)]+=1
    return f
'''
(work/"gap.py").write_text(src)
import sys,time
sys.path.insert(0,str(work))
import gap
for n in range(1,7):
    for cuts in range(1<<(n-1)):
        pts=[0]+[k for k in range(1,n) if cuts>>(k-1)&1]+[n]
        p=tuple(b-a for a,b in zip(pts,pts[1:]))
        f=gap.profile(p)
        assert list(f)==list(gap.trees(p)) and sum(f)==gap.counts(p),p
print("module:",work,"verified 63 ordered profiles against explicit trees")
for p in [(19,2,11,3,8),(2,25,3,17,1,13,2,19),(23,3,17,2,11,1,8,2,25,3,17)]:
    start=time.monotonic()
    f=gap.profile(p)
    assert sum(f)==gap.counts(p)
    h=sum(p)//2
    gs=[gap.gamma(list(f[gap.ix(h,i,0):gap.ix(h,i,0)+h-i+1])) for i in range(1,h)]
    print(p,"N",sum(p),"time",round(time.monotonic()-start,3),
          "interior rows",len(gs),"max gamma degree",max(map(len,gs))-1)
```
