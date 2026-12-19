```python
from pathlib import Path
import sys
work=Path("/tmp/ptolemy_circuits_u4cgkw2d")
sys.path.insert(0,str(work))
from circuits import *
src=r'''
from math import comb
from itertools import islice
from sympy import Matrix
import pickle
def ranked(I):
    # Colexicographic index of each increasing tuple.
    if not I.shape[1]: return np.zeros(len(I),dtype=np.int64)
    t=np.zeros(len(I),dtype=np.int64)
    for k in range(I.shape[1]):
        t+=np.array([comb(i,k+1) for i in range(1+int(I[:,k].max()))],dtype=np.int64)[I[:,k]]
    return t
def batches(N,k,bs=8192):
    it=combinations(range(N),k)
    while True:
        t=list(islice(it,bs))
        if not t: break
        yield np.array(t,dtype=np.int64)
def wedge_table(A):
    # Table of integral (r-1)-fold wedges. Build all minors by Laplace expansion.
    N,r=A.shape
    old=np.ones((1,1),dtype=np.int64)
    for k in range(1,r):
        rows=list(combinations(range(r),k)); prev={t:i for i,t in enumerate(combinations(range(r),k-1))}
        table=np.empty((comb(N,k),len(rows)),dtype=np.int64)
        for I in batches(N,k):
            p=old[ranked(I[:,:-1])]; a=A[I[:,-1]]
            ix=ranked(I)
            for h,R in enumerate(rows):
                table[ix,h]=sum((-1)**(k-1-i)*a[:,s]*p[:,prev[R[:i]+R[i+1:]]] for i,s in enumerate(R))
        old=table
    # Row h corresponds to omission of coordinate h, with its cofactor sign.
    return old[:,::-1]*np.array([(-1)**h for h in range(r)])
def algebraic_screen(ds,js):
    # Any independent D with e_j in its span extends to a basis. Cramer's
    # rule on every basis recovers the minimal direction set and its lattice step.
    arr=np.array(ds,dtype=np.int64)
    piv=Matrix(arr).rref()[1]; A=arr[:,list(piv)]
    N,r=A.shape
    assert all(j in piv for j in js)
    # Hadamard bound even for partial sums of the Laplace expansions used here.
    assert r*max(1,r*int(np.max(np.abs(A)))**2)**((r+1)//2)<2**62
    W=wedge_table(A)
    out={j:{} for j in js}; steps={j:Counter() for j in js}
    nonsing=0
    for I in batches(N,r):
        C=np.stack([(-1)**i*W[ranked(np.delete(I,i,axis=1))] for i in range(r)],axis=1)
        det=(C[:,0]*A[I[:,0]]).sum(axis=1)
        keep=det!=0
        det=det[keep]; C=C[keep]; I=I[keep]; nonsing+=len(det)
        for j in js:
            v=C[:,:,piv.index(j)]
            den=np.gcd.reduce(abs(v),axis=1)
            assert np.all(den>0) and np.all(det%den==0)
            g=abs(det)//den
            steps[j].update(dict(zip(*[x.tolist() for x in np.unique(g,return_counts=True)])))
            for h in np.flatnonzero(g>=2):
                use=v[h]!=0
                ix=tuple(I[h,use].tolist())
                if ix in out[j]: continue
                prim=tuple((v[h,use]//den[h]*int(np.sign(det[h]))).tolist())
                gap=int(g[h])
                exact=tuple(sum(int(a)*ds[i][q] for i,a in zip(ix,prim)) for q in range(arr.shape[1]))
                assert exact==tuple(gap*int(q==j) for q in range(arr.shape[1])) and gcd(*prim)==1
                out[j][ix]=(gap,prim)
    return out,steps,nonsing
'''
with (work/"circuits.py").open("a") as f: f.write(src)
exec(src)
P=supports(T7); E={a:edges(p) for a,p in P.items() if len(p)>1}
ds=sorted(set().union(*(set(e) for e in E.values())))
out,steps,nb=algebraic_screen(ds,(2,3,4))
for j in out:
    print("direction",T7[j],"independent bases",nb,"basis gap histogram",sorted(steps[j].items()))
    print("distinct g>=2 circuits by (size,g):", sorted(Counter((len(k),val[0]) for k,val in out[j].items()).items()))
with (work/"a7.pkl").open("wb") as f: pickle.dump((P,E,ds,out),f)
```
