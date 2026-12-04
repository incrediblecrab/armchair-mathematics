```python
from itertools import combinations_with_replacement as cwr, product
from collections import Counter
import numpy as np
from scipy.sparse import coo_matrix
from scipy.sparse.csgraph import connected_components

def repl(t,i,v):
    return tuple(sorted(t[:i]+(v,)+t[i+1:]))

def moves(t,k):
    for i,w in enumerate(t):
        if w<k: yield repl(t,i,w+1), k-w
        if w: yield repl(t,i,w-1), w

def pmoves(p):
    for i,t in enumerate(p):
        for u,w in moves(t,2):
            yield repl(p,i,u),w

def factor(V,F,k):
    V=list(V)
    ix={v:i for i,v in enumerate(V)}
    R,C,W=[],[],[]
    for i,v in enumerate(V):
        d=Counter()
        for u,w in F(v): d[ix[u]]+=w
        assert sum(d.values())==k
        for j,w in d.items():
            R.append(i); C.append(j); W.append(w)
    return ix, [np.asarray(a,dtype=np.int32) for a in (R,C,W)]

def system(split):
    pf=factor(cwr(cwr(range(3),4),3),pmoves,24)
    fs=[pf]+[factor(cwr(range(4),n),lambda t:moves(t,3),3*n) for n in split]
    shape=tuple(len(ix) for ix,_ in fs)
    N=int(np.prod(shape))
    X=np.arange(N,dtype=np.int32).reshape(shape)
    R,C,W=[],[],[]
    for i,(ix,(r,c,w)) in enumerate(fs):
        x=np.moveaxis(X,i,0).reshape(len(ix),-1)
        R.append(x[r].ravel()); C.append(x[c].ravel())
        W.append(np.repeat(w,x.shape[1]))
    p0=((0,)*4,)*3
    root=(p0,)+tuple((0,)*n for n in split)
    def single(i,v):
        t=list(root); t[i]=v
        return int(np.ravel_multi_index(tuple(d[q] for (d,_),q in zip(fs,t)),shape))
    Z=[0,single(0,repl(p0,0,(0,0,0,1)))]
    O=[single(0,repl(p0,0,(0,0,0,2)))]
    for i,n in enumerate(split,1):
        for k in (1,2,3):
            (O if k==3 else Z).append(single(i,(0,)*(n-1)+(k,)))
    return N,*map(np.concatenate,(R,C,W)),Z,O

def test(data,k):
    N,R,C,W,Z,O=data
    lab=np.arange(N,dtype=np.int32); lab[Z]=Z[0]; lab[O]=O[0]
    _,lab=np.unique(lab,return_inverse=True)
    for it in range(N):
        n=int(lab.max())+1
        z,o=lab[Z[0]],lab[O[0]]
        if z==o: return "contradiction",it
        A=coo_matrix((W,(R,lab[C])),shape=(N,n)).tocsr().tocoo()
        r,b,w=A.row,A.col,A.data
        a=lab[r]
        # w plus the minimum extra cost from already pinned targets,
        # conditional on a and b taking different colors.
        wz=np.zeros(N,np.int32); wo=np.zeros_like(wz)
        wz[r[b==z]]=w[b==z]; wo[r[b==o]]=w[b==o]
        extra=np.where(lab==z,wo,np.where(lab==o,wz,np.minimum(wz,wo)))
        force=(a!=b)&(w+np.where((b==z)|(b==o),0,extra[r])>k)
        if not force.any(): return "residual classes",n,it
        eq=coo_matrix((np.ones(force.sum(),np.int8),(a[force],b[force])),shape=(n,n))
        _,rel=connected_components(eq,directed=False)
        lab=rel[lab]

for split in [(5,),(2,3)]:
    data=system(split)
    for k in (5,6,7,8):
        print(split,k,test(data,k),flush=True)
```
