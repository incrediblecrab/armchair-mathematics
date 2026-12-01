```python
import numpy as np
from scipy.sparse import csr_matrix
from itertools import combinations
from fractions import Fraction
import time
start=time.monotonic()
def reps(n,perms):
    masks=np.arange(1<<n,dtype=np.uint32);ids=masks.copy();tabs=[]
    for p in perms:
        tab=np.zeros_like(masks)
        for i,j in enumerate(p):
            k=1<<i;tab[k:2*k]=tab[:k]+(1<<j)
        tabs.append(tab)
    while True:
        orig=ids.copy()
        for tab in tabs:ids=np.minimum(ids,ids[tab])
        ids=ids[ids]
        if np.array_equal(ids,orig):return np.flatnonzero(ids==masks)
I=reps(15,[[f(x)-1 for x in range(1,16)] for f in (lambda x:((x<<1)&15)+(x>>3),lambda x:x^((x&1)<<1))])
O=reps(16,[[x^(1<<i) for x in range(16)] for i in range(4)])
# Each subspace is its bitmask of nonzero vectors (bit v-1).
def join1(U,v):
    if (U>>(v-1))&1:return U
    V=U|(1<<(v-1));a=U
    while a:
        b=a&-a;a-=b;V|=1<<((b.bit_length()^v)-1)
    return V
uset={0};layers=[[0]]
for i in range(5):
    nxt={join1(U,v) for U in layers[-1] for v in range(1,32) if not ((U>>(v-1))&1)}
    layers.append(sorted(nxt));uset|=nxt
subs=sum(layers,[]);idx={v:i for i,v in enumerate(subs)};N=len(subs)
def spantab(vs):
    a=np.zeros(1<<len(vs),dtype=np.int16)
    for i,v in enumerate(vs):
        join=np.array([idx[join1(U,v)] for U in subs],dtype=np.int16)
        k=1<<i;a[k:2*k]=join[a[:k]]
    return a
inner=spantab(range(1,16));outer=spantab(range(16,32))
joins=np.empty((N,N),np.int16)
for j,V in enumerate(subs):
    basis=[];T=0
    for v in range(1,32):
        if (V>>(v-1))&1 and not (T>>(v-1))&1:basis.append(v);T=join1(T,v)
    for i,U in enumerate(subs):
        for v in basis:U=join1(U,v)
        joins[i,j]=idx[U]
W=[np.array(layer,dtype=np.int64) for layer in layers]
z={(i,j):csr_matrix(((W[i][:,None]&W[j])==W[j]).astype(np.int32)) for i in range(2,5) for j in range(1,i)}
sub=np.array(subs,dtype=np.int64)
out=outer[(sub[:,None]>>15)&O]
cuts=np.cumsum([len(x) for x in W])[:-1]
def beta(mask,A):
    # Compute Mobius to the top of the rank-selected flats poset.
    ms={};m=-np.ones(A[5].shape[1],dtype=np.int64)
    for i in range(1,5):
        if not (mask>>(i-1))&1:continue
        row=np.full(A[i].shape,-1,dtype=np.int32)
        for j,c in ms.items():row-=z[i,j]@c
        row*=A[i];ms[i]=row;m-=row.sum(axis=0)
    return (-1)**(mask.bit_count()+1)*m
num=0;bad=0;min_ratio=None;wh=None
for si in I:
    a=inner[sub&si]
    A=np.split((joins[a[:,None],out]==np.arange(N)[:,None]),cuts)
    ix=A[5][0]
    if not ix.any():continue
    A=[x[:,ix] for x in A]
    b=beta(15,A);g1=sum(beta(15^(1<<j),A) for j in (0,1,2));g2=beta(10,A)
    assert (b>0).all() and (g1>=0).all() and (g2>=0).all()
    dis=g1*g1-4*b*g2
    bad+=int(np.sum(dis<0));num+=len(b)
    ratios=g1*g1/(4*b*g2)
    l=int(np.argmin(ratios));res=Fraction(int(g1[l])**2,4*int(b[l]*g2[l]))
    if min_ratio is None or res<min_ratio:min_ratio=res;wh=(si,O[ix][l],b[l],g1[l],g2[l])
print("rank-five binary reps tested",num,"failures",bad,"min discriminant ratio",min_ratio,wh,"seconds",time.monotonic()-start)
```
