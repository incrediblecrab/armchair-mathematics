```python
from pathlib import Path
import tempfile

work = Path(tempfile.mkdtemp(prefix="hl13-"))
print("WORK", work, flush=True)
src = r'''
from collections import Counter
from functools import cache
from pathlib import Path
from math import prod
import pickle
import numpy as np

@cache
def parts(n, cap=13):
    if n == 0:
        return ((),)
    return tuple(sorted((i,) + p for i in range(1, min(n,cap)+1)
                        for p in parts(n-i,i)))

@cache
def hooks(p):
    return {(i,j):(v-j-1, sum(w>j for w in p[i+1:])+1)
            for i,v in enumerate(p) for j in range(v)}

@cache
def c(p):
    return Counter(hooks(p).values())

def strip(p,v):
    return len(p)<=len(v) and all(0<=z-(p[i] if i<len(p) else 0)<=1
                                  for i,z in enumerate(v))

def ratio(l,p,v):
    # c_l/c_v times the Macdonald vertical-strip coefficient psi'_{v/p}.
    f=c(l).copy()
    f.subtract(c(v))
    rows={i for i,z in enumerate(v) if z!=(p[i] if i<len(p) else 0)}
    cols={v[i]-1 for i in rows}
    for (i,j),(a,b) in hooks(p).items():
        if j in cols and i not in rows:
            A,B=hooks(v)[i,j]
            f.update([(A,B),(a+1,b-1)])
            f.subtract([(A+1,B-1),(a,b)])
    return f

@cache
def gauss(n,r):
    if r==0 or r==n:
        return (1,)
    x,y=gauss(n-1,r),gauss(n-1,r-1)
    z=[0]*(r*(n-r)+1)
    for i,b in enumerate(x): z[i]+=b
    for i,b in enumerate(y): z[i+n-r]+=b
    return tuple(z)

@cache
def hl(p,v):
    g=[1]
    for j in set(v):
        r=sum(w>=j for w in v)-sum(w>=j for w in p)
        y=gauss(v.count(j),r)
        z=[0]*(len(g)+len(y)-1)
        for i,b in enumerate(y):
            for h,a in enumerate(g): z[i+h]+=a*b
        g=z
    return tuple(g)

def mag(X):
    return max(abs(int(X.min())),abs(int(X.max())))

limit=2**62
def safe(X,bound):
    if X.dtype!=object and bound>=limit:
        return X.astype(object)
    return X

def product_bins(X,f):
    fs=list(f.elements())
    I,J=X.shape[1:]
    U=I+sum(a for a,b in fs)
    V=J+sum(b for a,b in fs)
    X=safe(X,mag(X)<<len(fs))
    Y=np.zeros((len(X),U,V),dtype=X.dtype)
    Y[:,:I,:J]=X
    for a,b in fs:
        Y[:,a:a+I,b:b+J]-=Y[:,:I,:J]
        I+=a
        J+=b
    return Y

def divide_bin(X,a,b):
    _,I,J=X.shape
    M=min([I//a if a else I+J, J//b if b else I+J])
    X=safe(X,mag(X)<<(M.bit_length()))
    u,v=a,b
    while u<I and v<J:
        X[:,u:,v:]+=X[:,:I-u,:J-v]
        u*=2
        v*=2
    if a: assert not np.any(X[:,I-a:,:]), ("q remainder",a,b)
    if b: assert not np.any(X[:,:,J-b:]), ("t remainder",a,b)
    return X[:,:I-a,:J-b]

def trim(X):
    q=np.flatnonzero(np.any(X,axis=(0,2)))
    t=np.flatnonzero(np.any(X,axis=(0,1)))
    assert len(q) and len(t)
    X=X[:,:q[-1]+1,:t[-1]+1]
    if X.dtype==object and mag(X)<limit: X=X.astype(np.int64)
    return np.ascontiguousarray(X)

def dominated(m,l):
    return all(sum(m[:i])<=sum(l[:i]) for i in range(1,len(m)+1))

def run(folder):
    folder=Path(folder)
    data={():np.ones((1,1,1),dtype=np.int64)}
    for n in range(1,14):
        path=folder/("B%02d.pkl"%n)
        if path.exists():
            with path.open("rb") as f: data.update(pickle.load(f))
            continue
        P=parts(n)
        row={}
        for idx,l in enumerate(P):
            p=tuple(v-1 for v in l if v>1)
            X=data[p]
            E=[]
            for i,m in enumerate(parts(sum(p))[:len(X)]):
                if not X[i].any(): continue
                for j,v in enumerate(P):
                    if strip(m,v):
                        assert j<=idx
                        E.append((i,j,hl(m,v)))
            T=max(len(g) for _,_,g in E)-1
            X=safe(X,mag(X)*sum(sum(g) for _,_,g in E))
            H=np.zeros((idx+1,X.shape[1],X.shape[2]+T),dtype=X.dtype)
            for i,j,g in E:
                for s,w in enumerate(g):
                    H[j,:,s:s+X.shape[2]]+=w*X[i]
            w=c(l).copy()
            w.subtract(c(p))
            terms=[(1,H,w)]
            for v in P[:idx]:
                if strip(p,v): terms.append((-1,row[v],ratio(l,p,v)))
            assert not (+ratio(l,p,l)) and not (-ratio(l,p,l))
            D=Counter()
            for _,_,w in terms: D |= -w
            arr=[]
            for s,X,w in terms:
                f=D.copy()
                f.update(w)
                assert not (-f)
                arr.append((s,product_bins(X,+f)))
            I=max(Y.shape[1] for _,Y in arr)
            J=max(Y.shape[2] for _,Y in arr)
            dtype=object if sum(mag(Y) for _,Y in arr)>=limit or any(
                Y.dtype==object for _,Y in arr) else np.int64
            V=np.zeros((idx+1,I,J),dtype=dtype)
            for s,Y in arr:
                sl=V[:len(Y),:Y.shape[1],:Y.shape[2]]
                if s==1: sl+=Y
                else: sl-=Y
            for a,b in D.elements(): V=divide_bin(V,a,b)
            V=trim(V)
            diag=product_bins(np.ones((1,1,1),dtype=np.int64),c(l))[0]
            assert np.array_equal(V[idx,:diag.shape[0],:diag.shape[1]],diag)
            assert np.count_nonzero(V[idx])==np.count_nonzero(diag)
            assert all(not V[i].any() for i,m in enumerate(P[:idx]) if not dominated(m,l))
            row[l]=V
        data.update(row)
        with path.open("xb") as f: pickle.dump(row,f,protocol=5)
        strict=sum(dominated(m,l) for j,l in enumerate(P) for m in P[:j])
        nonzero=sum(sum(bool(y.any()) for y in X[:-1]) for X in row.values())
        print("n, shapes, strict, nonzero, max |b_ij|:",n,len(P),strict,nonzero,
              max(mag(X) for X in row.values()),flush=True)
'''
(work/"pieri.py").write_text(src)
ns={}
exec(src,ns)
ns["run"](work)
```
