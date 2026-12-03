```python
from pathlib import Path
src3 = r'''
from redblue_kv_exact_300e2cbf import Model,C2,C3
from itertools import product,islice
from math import gcd
import numpy as np
from time import monotonic

def line_vectors(m,A):
    l=len(m.L)
    it=product(*(range(1+A//int(g)) for g in m.stars.max(axis=0)))
    while True:
        batch=list(islice(it,8192))
        if not batch: return
        b=np.array(batch)
        b=b[(b@m.stars.T<=A).all(axis=1)]
        if not len(b): continue
        c=np.column_stack([((b@w.T+d-1)//d).max(axis=1) for w,d in m.local])
        base=b@m.top[:,:l].T+c@m.top[:,l:].T
        ix=np.flatnonzero((base<=A*m.den).all(axis=1))
        for i in ix: yield b[i],c[i],base[i]

def blocks(m,A,base):
    l,h=len(m.L),len(m.H)
    cuts={}
    for col,cap in zip(m.top[:,l:],A*m.den-base):
        g=gcd(*map(int,col))
        if not g: continue
        t=tuple(map(int,col//g))
        cuts[t]=min(cuts.get(t,int(cap)//g),int(cap)//g)
    U=np.array(list(cuts)); rhs=np.array(list(cuts.values()))
    limits=np.min(np.where(U>0,rhs[:,None]//np.maximum(U,1),A+1),axis=0)
    order=np.argsort(limits)
    def extend(i,ds):
        if i==h:
            yield ds
            return
        j=order[i]; mask=U[:,j]>0
        cap=((rhs[mask]-ds@U[mask].T)//U[mask,j]).min(axis=1)
        n=cap+1
        assert min(n)>=1
        v=np.repeat(ds,n,axis=0)
        v[:,j]=np.arange(len(v))-np.repeat(np.cumsum(n)-n,n)
        for k in range(0,len(v),2048):
            yield from extend(i+1,v[k:k+2048])
    yield from extend(0,np.zeros((1,h),dtype=int))

def scan(m,A):
    start=monotonic(); l=len(m.L)
    big=np.zeros(A+1,dtype=int); zeros=big.copy()
    neg=0; best=[None]*(A+1); nontrivial=None; bcount=0
    for b,c0,base in line_vectors(m,A):
        bcount+=1
        q=int((b*b)@m.ml); f=int(C2(b)@m.ml)
        vk=int(((2-2*m.k)*b**3)@m.ml)
        pk=int((C2(b)+(2-2*m.k)*C3(b+1))@m.ml)
        for ds in blocks(m,A,base):
            low=((base+ds@m.top[:,l:].T+m.den-1)//m.den).max(axis=1)
            c=c0+ds
            v0=vk-c**3@m.mh+c@(m.inc.T@(3*b*b*m.ml))
            p0=pk-C3(c)@m.mh+c@(m.inc.T@(C2(b)*m.ml))
            for a in range(max(1,int(low.min())),A+1):
                V=a**3-3*a*q+v0; P=C3(a-1)-a*f+p0
                ix=np.flatnonzero((low<=a)&(V>0))
                if not len(ix): continue
                big[a]+=len(ix); zeros[a]+=np.count_nonzero(P[ix]==0)
                neg+=np.count_nonzero(P[ix]<0)
                j=ix[np.argmin(P[ix])]
                row=(int(P[j]),int(V[j]),tuple(map(int,b)),tuple(map(int,c[j])))
                if best[a] is None or row<best[a]: best[a]=row
                if max(b)>=2 and (nontrivial is None or (row[0],a,row[1:])<nontrivial):
                    nontrivial=(row[0],a,row[1:])
    print((m.R,m.B),'a<=',A,'line vectors',bcount,'big',int(sum(big)),'zeros',int(sum(zeros)),
          'neg',neg,'min P by a',[r[0] for r in best[1:]],'endpoint minimizer (P,V,b,c)',best[-1],
          'min with line>=2',nontrivial,'scan sec',round(monotonic()-start,1),flush=True)
'''
p=Path("redblue_kv_scan_300e2cbf.py")
if p.exists(): assert p.read_text()==src3
else:
    with p.open('x') as out: out.write(src3)
exec(src3)
for R,B,A in [(3,3,14),(2,3,14),(3,2,14),(2,4,12),(4,2,12),(3,4,12),(4,3,12),(4,4,12)]:
    scan(Model(R,B),A)
```
