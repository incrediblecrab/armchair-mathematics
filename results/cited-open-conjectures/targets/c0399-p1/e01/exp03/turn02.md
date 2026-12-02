```python
import base64, itertools, json, math, zlib
from collections import Counter
import numpy as np
import sympy as sp

raw = "c-oziI|{=v5Jc~?tyN?{l2cnn4k2{^Yh*u?Vr&Q`s2Fw(Z)V(DPDLLayuApPHh3VS-biG^!U)}L37e5sNRZ6t#0tU0U5{Uh9Jbv`<RGHb=t8W6SZ_q6Zym{PL$ET-Kg3JNAd)v6#IjabhNbt_eo2m%r>ZX5W9MHrz9dhvglDn`hip|~>ACYN=LsgcxRib7<uN2AzEYU9$LR7&pZVUPzX92FZ9@"
records = json.loads(zlib.decompress(base64.b85decode(raw)))

def matrix(n, edges):
    M = np.zeros((n,n), dtype=np.int64)
    for edge in edges:
        i,j,a,b = map(int,edge)
        M[i,j],M[j,i] = a,b
    return M

def certify(rec):
    n,h,k,rn,bn,re,be,d = rec
    G,D = matrix(n,re),matrix(n,be)
    assert not (G*D).any() and np.array_equal(G@D,D@G)
    assert len(set(d)) >= 3
    for A in [G,D]:
        assert np.array_equal(np.diag(d)@A,A.T@np.diag(d))
    color = {0:0}
    queue = [0]
    for i in queue:
        for j in np.flatnonzero((G+D)[i]):
            if j not in color:
                queue.append(int(j))
                color[j] = 1-color[i]
            assert color[i] != color[j]
    parts = [[i for i in range(n) if color[i]==p] for p in (0,1)]
    # Commuting finite-Dynkin pair certificate, including a common strictly
    # subadditive integral labeling for the column convention.
    I = sp.eye(n)
    g,b = sp.Matrix(G.T),sp.Matrix(D.T)
    w = (2*I-g).inv()*(2*I-b).inv()*sp.ones(n,1)
    w *= math.lcm(*(int(x.q) for x in w))
    w /= math.gcd(*(int(x) for x in w))
    assert min(w)>0 and min((2*I-g)*w)>0 and min((2*I-b)*w)>0
    # Independent full-period certificate: mutate the principal extension
    # and require the labeled exchange matrix AND tropical y-seed to return.
    # Tropical seed periodicity then gives universal seed periodicity.
    B = np.array([1 if color[i] else -1 for i in range(n)])[:,None]*(G-D)
    initial = np.vstack((B,np.eye(n,dtype=np.int64)))
    E = initial.copy()
    half = None
    for step in range(1,h+k+1):
        for part in parts:
            for v in part:
                col,row = E[:,v,None].copy(),E[v,None,:].copy()
                E += np.maximum(col,0)*np.maximum(row,0)-np.minimum(col,0)*np.minimum(row,0)
                E[:,v] *= -1
                E[v,:] *= -1
        assert np.array_equal(E[:n],B)
        if 2*step==h+k:
            C = E[n:]
            half = (C.argmax(axis=0).tolist() if np.array_equal(
                np.sort(C,axis=0),np.sort(initial[n:],axis=0)
            ) and np.all(C.sum(axis=1)==1) else C.tolist())
    assert np.array_equal(E,initial)
    print("PAIR",rn,bn,"R",re,"B",be,"levels",d,"black",parts[0],
          "gap rank",(g-b).rank(),"subadditive",list(map(int,w)),
          "half C",half,"full C=I",flush=True)
    return G,D,parts

def scalar_certificate(rec, certified, label):
    n,h,k,*_ = rec
    G,D,parts = certified
    x = list(map(int,label))
    start = x[:]
    gs = []
    for _ in range(h+k):
        gaps = [None]*n
        for part in parts:
            for v in part:
                r = sum(x[i]*int(G[i,v]) for i in range(n))
                b = sum(x[i]*int(D[i,v]) for i in range(n))
                gaps[v] = r-b
                x[v] = max(r,b)-x[v]
        gs.append(gaps)
    reds = [sum(row[i]>0 for row in gs) for i in range(n)]
    assert x==start and all(all(row) for row in gs) and sum(reds)!=h*n
    print("HIT",json.dumps(dict(record=rec,black=parts[0],label=start,
          signed_gaps_by_round=gs,reds=reds,returned=x)),flush=True)

def replay(rec, certified, batches, source):
    n,h,k,_,_,_,_,d = rec
    G,D,parts = certified
    levels = sorted(set(d))
    bylevel = np.array([[int(di==lev) for lev in levels] for di in d])
    patterns,devs,totals = set(),Counter(),Counter()
    tried = tied = 0
    for start in batches:
        x = start.copy()
        ok = np.ones(len(x),dtype=bool)
        R = np.zeros_like(x)
        peak = int(np.abs(x).max())
        for _ in range(h+k):
            for ix in parts:
                # A conservative bound before each int64 matrix product and subtraction.
                assert peak < 2**59 // (3*n+1)
                r,b = x@G[:,ix],x@D[:,ix]
                ok &= (r!=b).all(axis=1)
                R[:,ix] += r>b
                x[:,ix] = np.maximum(r,b)-x[:,ix]
                peak = int(np.abs(x).max())
        assert np.array_equal(x,start)
        tried += len(x)
        tied += int((~ok).sum())
        bad = np.flatnonzero(ok & (R.sum(axis=1)!=h*n))
        if len(bad):
            scalar_certificate(rec,certified,start[bad[0]])
            return True
        dev = R[ok]-h
        for a,count in zip(*np.unique(dev@bylevel,axis=0,return_counts=True)):
            devs[tuple(map(int,a))] += int(count)
        for t,count in zip(*np.unique(R[ok].sum(axis=1),return_counts=True)):
            totals[int(t)] += int(count)
        patterns.update(tuple(map(int,a)) for a in np.unique(dev,axis=0))
    print(source,"tested",tried,"rejected",tied,"red totals",dict(totals),
          "level order",levels,"level deviations",sorted(devs.items()),
          "distinct vertex subtotals",len(patterns),
          "max vertex deviation",max((max(map(abs,a)) for a in patterns),default=None),flush=True)
    return False

def grid(n):
    it = itertools.product(range(-2,3),repeat=n)
    while batch := list(itertools.islice(it,4096)):
        yield np.array(batch,dtype=np.int64)

certs = [certify(r) for r in records]
for j,(rec,cert) in enumerate(zip(records,certs)):
    print("REPLAY",j,flush=True)
    if replay(rec,cert,grid(rec[0]),"[-2,2]^n"):
        break
    rng = np.random.default_rng(20261202+j)
    batches = (rng.integers(-10000,10001,(4096,rec[0]),dtype=np.int64) for _ in range(8))
    if replay(rec,cert,batches,"seeded [-10000,10000]^n"):
        break
```
