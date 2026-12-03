```python
from collections import Counter
from fractions import Fraction
from itertools import product
from math import prod
import random
import numpy as np

def held():
    # He on He/(Sp4(4):2), with subdegrees 1,136,136,425,1360.
    # Aut(He) extends the stabilizer to Sp4(4):4. Its graph automorphism
    # exchanges the two 136-orbits. The other two suborbits correspond
    # to a chamber and to the subfield subgroup Sp4(2), respectively.
    G, H, n = 4030387200, 1958400, 2058
    assert H*n == G
    rng = random.Random(2058)
    mul = np.array([[0,0,0,0],[0,1,2,3],[0,2,3,1],[0,3,1,2]],dtype=np.uint8)
    V = np.array(list(product(range(4),repeat=4)),dtype=np.uint8)
    wt = np.array([64,16,4,1],dtype=np.int32)
    P = V[[next((int(x) for x in v if x),0)==1 for v in V]]
    assert len(P)==85
    lookup = np.full(256,-1,dtype=np.int16)
    for t in (1,2,3):
        lookup[mul[t,P]@wt] = np.arange(85)
    def pairing(X,v):
        return np.bitwise_xor.reduce(mul[X,v[[1,0,3,2]]],axis=1)
    def transvection(v,t):
        Y = P ^ mul[mul[t,pairing(P,v)][:,None],v]
        return lookup[Y@wt].astype(np.uint16)
    gg = [transvection(P[i],t) for i,t in zip(rng.sample(range(85),8),[1,2]*4)]
    field = lookup[mul[P,P]@wt].astype(np.uint16)
    gg.append(field)
    def subset_action(seed,num):
        seed = tuple(sorted(seed))
        todo,idx = [seed],{seed:0}
        gs = [[] for _ in gg]
        for s in todo:
            x = np.array(s,dtype=np.uint16)
            for i,g in enumerate(gg):
                a = tuple(np.sort(g[x]).tolist())
                if a not in idx:
                    if len(todo)==num:
                        raise ArithmeticError("orbit too large")
                    idx[a]=len(todo)
                    todo.append(a)
                gs[i].append(idx[a])
        assert len(todo)==num, (len(todo),num)
        return [np.array(g,dtype=np.uint16) for g in gs]
    q = np.flatnonzero(mul[P[:,0],P[:,1]]==mul[P[:,2],P[:,3]])
    decomp = np.flatnonzero((~np.any(P[:,:2],axis=1))|(~np.any(P[:,2:],axis=1)))
    line = np.flatnonzero((P[:,1]==0)&(P[:,3]==0))
    flag = [int(lookup[64])]+line.tolist()
    binary = np.flatnonzero(np.max(P,axis=1)==1)
    assert list(map(len,(q,decomp,flag,binary)))==[25,10,6,15]
    pieces = [subset_action(s,m) for s,m in zip((q,decomp,flag,binary),(136,136,425,1360))]
    gs = [np.concatenate(([0],u+1,v+137,f+273,b+698)).astype(np.uint16)
          for u,v,f,b in zip(*pieces)]
    I = np.arange(n,dtype=np.uint16)
    assert all(np.array_equal(np.sort(g),I) for g in gs)
    def chain(gg,size):
        ts = []
        while size>1:
            if not gg: return None
            b = int(np.flatnonzero(gg[0]!=I)[0])
            pts,tr = [b],{b:I}
            for y in pts:
                for g in gg:
                    z = int(g[y])
                    if z not in tr:
                        pts.append(z)
                        tr[z]=g[tr[y]]
            assert size%len(pts)==0
            size //= len(pts)
            ts.append(np.array(list(tr.values())))
            if size>1:
                inv={y:np.argsort(t).astype(np.uint16) for y,t in tr.items()}
                ng=[]
                for _ in range(300):
                    y,g=rng.choice(pts),rng.choice(gg)
                    a=inv[int(g[y])][g[tr[y]]]
                    if np.any(a!=I): ng.append(a)
                    if len(ng)==45: break
                gg=ng
        return ts
    for _ in range(6):
        ts=chain(gs,H)
        if ts is not None: break
    else: raise ArithmeticError("could not certify stabilizer order")
    lens=list(map(len,ts))
    assert prod(lens)==H
    cut=min(range(len(ts)+1),key=lambda j:max(prod(lens[:j]),prod(lens[j:])))
    def compose(ts):
        a=I[None,:]
        for t in ts: a=a[:,t].reshape(-1,n)
        return a
    A,B=compose(ts[:cut]),compose(ts[cut:])
    if len(A)>len(B): A,B=B,A
    B=np.argsort(B,axis=1).astype(np.uint16)
    hist=np.zeros(n+1,dtype=np.int64)
    for a in A:
        for i in range(0,len(B),256):
            c=np.count_nonzero(B[i:i+256]==a,axis=1)
            hist+=np.bincount(c,minlength=n+1)
    counts={y:int(c) for y,c in enumerate(hist) if c}
    assert min(counts)>=1 and counts[n]==1 and sum(counts.values())==H
    assert sum(y*c for y,c in counts.items())==5*H
    assert all(n*c%y==0 for y,c in counts.items())
    D=G-sum(n*c//y for y,c in counts.items())
    delta=Fraction(D,G)
    print("He/Sp4(4):2 stabilizer chain",lens,"subdegrees",[1,136,136,425,1360])
    print("fixed points : stabilizer elements",counts)
    print("D",D,"|G|",G,"delta",delta,"325D-89|G|",325*D-89*G)
held()
```
