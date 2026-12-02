```python
from itertools import combinations, product
from math import comb
from collections import Counter
import numpy as np
import sympy as sp

# H=135|246. Each letter appends the five successive gates 12,34,56,13,G.
# The first three commute on disjoint lanes and equal the single transfer 12|34|56.
# The closure permutation matters only through the preimage of the hub's odd side.
subs = list(combinations(range(6),3))
MAX = np.iinfo(np.int64).max
profiles = {}

def compositions(z):
    bars = np.array(list(combinations(range(z+5),5)), dtype=np.int64)
    return np.diff(np.pad(bars, ((0,0),(1,1)), constant_values=(-1,z+5)),axis=1)-1

def class_ids(key):
    _,ids,cnt = np.unique(key,return_inverse=True,return_counts=True)
    return ids,np.argsort(ids,kind='stable'),np.r_[0,np.cumsum(cnt)[:-1]],int(max(cnt))

for k in range(12):
    z=2*k
    x=compositions(z)
    assert np.all(x.sum(axis=1)==z) and len(x)==comb(z+5,5)
    b=z+1
    def key(cols):
        return sum(x[:,j]*b**i for i,j in enumerate(cols))
    A=class_ids(x[:,0]+x[:,1]+b*(x[:,2]+x[:,3]))
    D=class_ids(key([1,3,4,5]))
    G={'a':class_ids(key([2,4,5])), 'b':class_ids(key([1,3,5]))}  # a=124, b=135
    ends={S:x[:,S].sum(axis=1) for S in subs}
    start=ends[0,2,4]

    def step(F,ids,T):
        nxt,order,first,mult=T
        if F.dtype!=object and int(F.max())*mult>MAX:
            F=F.astype(object)
        return np.add.reduceat(F[ids[order]],first,axis=0),nxt

    def visit(w,F,ids):
        V,p=step(F,ids,A)
        W,q=step(V,p,D)
        for tag,T in G.items():
            name=w+tag
            m=len(name)
            Y,r=step(W,q,T)
            if k<=2+3*m:  # one independent Ehrhart count beyond the middle
                for S,e in ends.items():
                    vals=Y[r,e]
                    if vals.dtype!=object and int(vals.max())*len(vals)<=MAX:
                        ans=int(vals.sum())
                    else:
                        ans=sum(map(int,vals))
                    profiles.setdefault((name,S),[]).append(ans)
            if m<3:
                visit(name,Y,r)
    visit('',np.eye(z+1,dtype=np.int64),start)

t=sp.symbols('t')
def analyze(L,d):
    s=d-2
    h=[sum((-1)**j*comb(d+1,j)*L[i-j] for j in range(i+1)) for i in range(len(L))]
    g=[]
    for i in range(s//2+1):
        g.append(h[i]-sum(comb(s-2*a,i-a)*v for a,v in enumerate(g)))
    assert h[-1]==h[s-(len(h)-1)]
    return tuple(g)
def label(key):
    return key[0]+':'+''.join(str(j+1) for j in key[1])

for m in (1,2,3):
    d=4+6*m
    gs={key:analyze(L,d) for key,L in profiles.items() if len(key[0])==m}
    distinct=set(gs.values())
    nonreal=[]
    for g in distinct:
        p=sp.Poly.from_list(list(reversed(g)),gens=t)
        if sum(f.count_roots(-sp.oo,0)*e for f,e in p.sqf_list()[1])!=p.degree():
            nonreal.append(g)
    print("blocks,d,profiles,distinct,negative entries,zero entries,distinct with roots not all negative real:",
          m,d,len(gs),len(distinct),sum(v<0 for g in gs.values() for v in g[1:]),
          sum(v==0 for g in gs.values() for v in g[1:]),len(nonreal))
    print("coordinate minima:",tuple(map(min,zip(*gs.values()))))
    best=min(gs,key=lambda key:gs[key][-1])
    print("least last:",label(best),"L:",profiles[best],"gamma:",gs[best])
    for key,g in gs.items():
        if min(g)<0:
            print("NEGATIVE",label(key),profiles[key],g)
    if nonreal:
        key=next(key for key,g in gs.items() if g in nonreal)
        print("nonreal example:",label(key),gs[key])
```
