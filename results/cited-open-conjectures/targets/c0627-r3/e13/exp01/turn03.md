```python
from itertools import combinations, product
from collections import Counter
import numpy as np

# Pool ALL independent matchings before choosing the omissions. Translate
# one double to zero, write W=aff(D), and g=sum of the 24 distinct sites.
# With e=0,1,2 copies of the spare d omitted, the necessary and sufficient
# test is sum(4-e omitted singles)-g in H+(1-e)d. Thus the three coverage
# sets are Uplus, Uzero, -Uplus. They depend ONLY on the doubles.
rng = np.random.default_rng(350311)
def pm(t):
    if not t:
        yield ()
    else:
        for i in range(1,len(t)):
            for m in pm(t[1:i]+t[i+1:]):
                yield ((t[0],t[i]),)+m
M = np.array([m for s in range(11)
              for m in pm(tuple(i for i in range(11) if i!=s))])
sp = np.repeat(np.arange(11),945)
I = np.arange(len(M))
assert M.shape==(10395,5,2)

def rank(X):
    A = np.array(X,dtype=np.int16)%3
    r = 0
    for i in range(A.shape[1]):
        p = np.flatnonzero(A[r:,i])
        if len(p):
            k = r+p[0]
            A[[r,k]] = A[[k,r]]
            A[r] = A[r]*A[r,i]%3
            f = A[:,i].copy()
            f[r] = 0
            A = (A-f[:,None]*A[r])%3
            r += 1
    return r

def coord(D):
    X = (D-D[0])%3
    h = rank(X)
    J = next(J for J in combinations(range(X.shape[1]),h) if rank(X[:,J])==h)
    return X[:,J]

def cap(D):
    T = set(map(tuple,D))
    return len(T)==len(D) and all(tuple((-x-y)%3) not in T for x,y in combinations(D,2))

def tables(h):
    p = 3**np.arange(h)
    X = (np.arange(3**h)[:,None]//p%3).astype(np.int16)
    L = X[1:]
    L = L[L[np.arange(len(L)),(L!=0).argmax(axis=1)]==1]
    ev = (L@X.T%3).astype(np.uint8)
    return p,X,(L@p),ev
tab = {h:tables(h) for h in (6,7)}

def pooled(D):
    D = coord(D)
    h = D.shape[1]
    p,X,li,ev = tab[h]
    A = np.tile(np.eye(h,dtype=np.int16),(len(M),1,1))
    ok = np.ones(len(M),dtype=bool)
    for i in range(5):
        d = D[M[:,i,1]]-D[M[:,i,0]]
        v = (d[:,None,:]@A)[:,0,:]%3
        k = (v!=0).argmax(axis=1)
        ok &= v.any(axis=1)
        u = A[I,:,k]*v[I,k,None]
        A = (A-u[:,:,None]*v[:,None,:])%3
    A = A[ok]
    n = len(A)
    assert n>0
    ds = D[sp[ok]]
    cols = np.nonzero(A.any(axis=1))[1].reshape(n,h-5)
    B = np.take_along_axis(A,cols[:,None,:],axis=2)
    normals = [B[:,:,0]]
    if h==7:
        normals += [B[:,:,1], (B[:,:,0]+B[:,:,1])%3, (B[:,:,0]-B[:,:,1])%3]
    counts = np.zeros((3**h,3),dtype=np.int32)
    for a in normals:
        a = a*a[np.arange(n),(a!=0).argmax(axis=1),None]%3
        offsets = (a*ds).sum(axis=1)%3
        counts += np.bincount(3*(a@p)+offsets,minlength=3**(h+1)).reshape(-1,3)
    c = counts[li]
    # Character orthogonality over one projective normal contributes
    # 3*[normal(x)=normal(offset)]-1. Retain the zero character as well.
    def invert(c):
        out = np.full(len(X),n-int(c.sum()),dtype=np.int64)
        for start in range(0,len(li),100):
            sl = slice(start,start+100)
            out += 3*np.take_along_axis(c[sl],ev[sl],axis=1).sum(axis=0)
        div = 3**(h-5)
        assert np.all(out%div==0) and out.min()>=0 and out.sum()==n*3**5*div
        return out//div
    plus = invert(c)
    z = np.zeros_like(c)
    z[:,0] = c.sum(axis=1)
    zero = invert(z)
    assert zero[0]==n
    return n,int((zero==0).sum()),int((plus==0).sum()),int(zero.min()),int(plus.min())

def pyramid(h,b):
    # b-dimensional cap base plus h-b independent apex sites.
    m = 11-h+b
    for restart in range(100):
        B = [np.zeros(b,dtype=np.int16)]
        T = {tuple(B[0])}
        for z in rng.permutation(3**b):
            x = (z//(3**np.arange(b))%3).astype(np.int16)
            if tuple(x) in T or any(tuple((-x-y)%3) in T for y in B):
                continue
            B.append(x)
            T.add(tuple(x))
            if len(B)==m:
                break
        if len(B)==m and rank(B)==b:
            D = np.zeros((11,h),dtype=np.int16)
            D[:m,:b] = B
            D[m:,b:] = np.eye(h-b,dtype=np.int16)
            assert cap(D) and rank(D)==h
            return D
    raise RuntimeError("no spanning cap base")

prev = [
    [1034,1032,1662,1656,1495,1504,1554,1581,977,1058,1458],
    [1447,1448,2101,2104,2118,2127,1698,1644,1944,2025,1458]]
for ds in prev:
    D = (np.array(ds)[:,None]//(3**np.arange(7))%3).astype(np.int16)
    assert cap(D)
    print("previous template, rank",rank(D-D[0]),
          "(independent, holes Uzero, holes Uplus, min zero multiplicity, min plus multiplicity)",
          pooled(D),flush=True)

for h in (6,7):
    for b in range(3,h+1):
        H = Counter()
        mult = []
        worst = None
        for trial in range(12):
            D = pyramid(h,b)
            n,z,p,mz,mp = pooled(D)
            H[z,p] += 1
            mult.append((mz,mp))
            if worst is None or (p,z)>worst[:2]:
                worst = (p,z,(D@(3**np.arange(h))).tolist())
        print("rank",h,"apices",h-b,"hole histogram (Uzero,Uplus)",sorted(H.items()),
              "min cover multiplicities",np.min(mult,axis=0).tolist(),
              "worst template",worst if any(worst[:2]) else "full throughout",flush=True)
```
