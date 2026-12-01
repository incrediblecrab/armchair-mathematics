```python
from math import comb,log
from functools import lru_cache
import random,numpy as np
from itertools import accumulate
from fractions import Fraction

# Guard against the sandbox resetting between turns: this run is self-contained.
# Cone with apex, or cylinder without apex, of a GF(q)-represented matroid:
# above each point take all q affine lifts. Flats projecting injectively
# to a given rank-k flat are its q^k sections. The other flats contain
# the apex in their linear span and are full preimages of nonempty flats
# (also of the empty flat if the apex was retained).
def cone(A,q,apex=True):
    ids=[(i,0) for i in range(len(A))]+[(i,1) for i in range(len(A)) if i or apex]
    ix={a:b for b,a in enumerate(ids)}
    out=[]
    for i,b in ids:
        r,c=A[i]
        if not b:out.append((r,dict(c)));continue
        d={ix[j,0]:n*q**A[j][0] for j,n in (c|{i:1}).items()}
        d.update({ix[j,1]:n for j,n in c.items() if j or apex})
        out.append((r+1,d))
    return out
def trunc(A,r):
    ids=[i for i,(k,_) in enumerate(A) if k<r]+[len(A)-1]
    ix={a:b for b,a in enumerate(ids)}
    return [(min(r,A[j][0]),{ix[i]:c for i,c in A[j][1].items() if i in ix}) for j in ids]
def coloop(A):
    return cone(A,1)
def merge(A):
    out=[];reg={};idx=[]
    for r,c in A:
        d={}
        for i,v in c.items():d[idx[i]]=d.get(idx[i],0)+v
        k=(r,tuple(sorted(d.items())))
        if k not in reg:reg[k]=len(out);out.append((r,d))
        idx.append(reg[k])
    return out
def H(A):
    fs=[[1]]
    for r,c in A[1:]:
        diff=[0]*(r+2)
        for i,z in c.items():
            d=r-A[i][0]; m=(-1 if d%2==0 else 1)*z
            for k,v in enumerate(fs[i]):
                a=m*v;diff[k]+=a;diff[k+d+1]-=a
        fs.append(list(accumulate(diff[:-1])))
    h=fs[-1][:]
    for i,z in A[-1][1].items():
        m=(-1)**(r-A[i][0])*z
        for k,v in enumerate(fs[i]): h[k]+=m*v
    assert h[0]==0 and h[1:]==h[:0:-1]
    return h[1:]
def gamma(h):
    d=len(h)-1;g=[]
    for j in range(d//2+1):g.append(h[j]-sum(v*comb(d-2*k,j-k) for k,v in enumerate(g)))
    return g
def score(g):
    if len(g)<3:return 100
    s=(log(g[0])-log(g[-1]))/(len(g)-1)
    v=[np.exp(log(a)+i*s-log(g[0])) for i,a in enumerate(g)]
    roots=np.roots(v[::-1])
    if max(abs(x.imag/x) for x in roots)>1.e-6:return -max(abs(x.imag/x) for x in roots)
    return min(np.diff(np.sort(np.log(abs(roots)))))
def U(r,n):
    return [(j,{i:comb(j if j<r else n,i) for i in range(j)}) for j in range(r+1)]
random.seed(173)
best={}
for _ in range(2500):
    q=random.choice([2,4,11,101,1009,10007])
    a=U(1,1); desc=(1,)
    for j in range(random.randint(4,13)):
        # Allow increasing field sizes via embeddings. Skip projections
        # of potential counterexamples until the construction is verified.
        if len(a)>1100:break
        op=random.choices(['A','C','B','F'],[3,4,2,1])[0]
        if op=='F' and a[-1][0]<3:op='A'
        if op=='F':
            a=merge(trunc(coloop(a),a[-1][0]))
        else:
            a=merge(cone(a,1 if op=='B' else q,op!='A'))
        desc+=(op,)
        r=a[-1][0]
        if r>=5:
            g=gamma(H(a));s=score(g)
            if r not in best or s<best[r][0]:best[r]=(round(s,6),q,desc)
            if s<0:print("CANDIDATE",q,desc,g,flush=True);raise SystemExit
print(best)
```

