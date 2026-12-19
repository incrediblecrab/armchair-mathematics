```python
import itertools, math
from fractions import Fraction
from collections import Counter
import networkx as nx
import numpy as np

rng = np.random.default_rng(625019)
C = np.zeros((4,4), dtype=np.int64)
C[1:,1:] = 3*np.eye(3,dtype=np.int64)-1
count = Counter()
best = {}

def exact(A, w, E, B):
    w = list(map(int,w))
    n = sum(w)
    ew = [w[i]*w[j] for i,j in E]
    m = sum(ew)
    D = 3*m
    N = np.asarray(ew, dtype=np.int64) @ B
    S = sum(w[i]*w[j]*(D*int(A[i,j])+int(N[i*len(w)+j]))**2
            for i,j in itertools.product(range(len(w)),repeat=2))
    return n,m,Fraction(9*S,4*(n*D)**2)

def test(name,A,weights):
    k = len(A)
    E = np.argwhere(np.triu(A,1))
    if not len(E):
        return
    i,j = E.T
    c = 2*A[i]+A[j]
    assert not np.any(((c==3).astype(int) @ A)*(c==3))
    r = 3 if np.any(c==3) else 2
    B = C[c[:,:,None],c[:,None,:]].reshape(len(E),-1)
    for start in range(0,len(weights),32):
        w = np.asarray(weights[start:start+32],dtype=np.int64)
        n = w.sum(axis=1)
        ew = w[:,i]*w[:,j]
        m = ew.sum(axis=1)
        good = 18*m > 4*n*n
        w,n,ew,m = w[good],n[good],ew[good],m[good]
        if not len(n):
            continue
        N = (ew @ B).reshape(-1,k,k)
        X = A+N/(3*m[:,None,None])
        v = (9/4)*np.einsum("bi,bij,bj->b",w,X**2,w)/n**2
        idx = int(np.argmax(v))
        key = (name,r)
        count[key,"dense"] += len(n)
        count[key,"shared fails (screen)"] += int((v>1+1e-12).sum())
        if key not in best or v[idx] > best[key][0]+1e-14:
            ne,me,ratio = exact(A,w[idx],E,B)
            mask = sum(int(A[a,b])<<h for h,(a,b) in enumerate(itertools.combinations(range(k),2)))
            best[key] = (float(ratio),ratio,k,hex(mask),w[idx].tolist(),ne,me)
        if np.any(v>1+1e-12):
            assert exact(A,w[idx],E,B)[2] > 1

for G in nx.graph_atlas_g():
    k = len(G)
    if k<3 or any(len(cl)>=4 for cl in nx.find_cliques(G)):
        continue
    A = nx.to_numpy_array(G,dtype=np.int64)
    w = np.rint(np.exp(rng.uniform(0,6,(96,k)))).astype(int)
    w[:1] = 1
    tris = np.array([t for t in itertools.combinations(range(k),3)
                     if all(A[a,b] for a,b in itertools.combinations(t,2))],dtype=int)
    if len(tris):
        rows = np.arange(32)
        tri = tris[rng.integers(len(tris),size=32)]
        w[32:64] = rng.integers(1,8,(32,k))
        w[32+rows[:,None],tri] = rng.integers(40,401,(32,3))
    test("atlas",A,w)

for s in (3,4,6,9):
    k = 3*s
    part = np.arange(k)//s
    for rep in range(70):
        A = (part[:,None]!=part[None,:]).astype(np.int64)
        if rep%3==0:
            pairs = np.argwhere(np.triu(A,1))
            rng.shuffle(pairs)
            for i,j in pairs[:1+rep%max(2,s)]:
                A[i,j]=A[j,i]=0
        elif rep%3==1:
            p = rng.uniform(.68,.99,(3,3))
            a,b = np.triu_indices(k,1)
            rem = rng.random(len(a))>p[part[a],part[b]]
            A[a[rem],b[rem]]=A[b[rem],a[rem]]=0
        else:
            A[:s,s:2*s] &= (np.arange(s)[:,None]!=np.arange(s)[None,:])
            A[s:2*s,:s]=A[:s,s:2*s].T
        w = np.rint(np.exp(rng.uniform(0,4,(48,k))+rng.uniform(0,2,(48,3))[:,part])).astype(int)
        w[0] = 1
        test("tripartite-errors",A,w)

for key,b in sorted(best.items()):
    print(key,"counts",count[key,"dense"],count[key,"shared fails (screen)"],
          "max exact 9||A+Y||^2/(4n^2)",str(b[1]),"~",b[0],
          "k,mask,w,n,m",b[2:])
```

