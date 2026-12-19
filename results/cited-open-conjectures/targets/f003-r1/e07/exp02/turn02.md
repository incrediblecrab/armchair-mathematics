```python
from itertools import product
from collections import Counter
from math import lcm
from random import Random
import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import connected_components
from sympy.combinatorics import Permutation, PermutationGroup

def field(p, poly):
    e = len(poly)-1
    Q = p**e
    digits = [[a//p**i % p for i in range(e)] for a in range(Q)]
    A = np.empty((Q,Q), dtype=np.int16)
    T = np.empty_like(A)
    for a,x in enumerate(digits):
        for b,y in enumerate(digits):
            A[a,b] = sum((x[i]+y[i])%p*p**i for i in range(e))
            z = [0]*(2*e-1)
            for i,j in product(range(e), repeat=2):
                z[i+j] += x[i]*y[j]
            for k in range(2*e-2,e-1,-1):
                for i in range(e):
                    z[k-e+i] -= z[k]*poly[i]
            T[a,b] = sum(z[i]%p*p**i for i in range(e))
    inv = [0]+[int(np.flatnonzero(T[a]==1)[0]) for a in range(1,Q)]
    return A,T,np.array(inv)

def classical(kind,dim,q,p,poly,expected):
    A,T,inv = field(p,poly)
    Q = len(A)
    neg = np.argmin(A, axis=1)
    assert np.all(A[np.arange(Q),neg]==0)
    pts = np.array([(0,)*i+(1,)+tail for i in range(dim)
                    for tail in product(range(Q),repeat=dim-i-1)], dtype=np.int16)
    if kind=="U":
        bar = np.ones(Q,dtype=int)
        for _ in range(q):
            bar = T[bar,np.arange(Q)]
        norm = np.zeros(len(pts),dtype=int)
        for col in pts.T:
            norm = A[norm,T[col,bar[col]]]
        pts = pts[norm==0]
        scalars = [i for i in range(1,Q) if A[i,bar[i]]==0]
        assert len(pts)==q**3+1 and len(scalars)==q-1
    else:
        scalars = range(1,Q)
    n = len(pts)
    radix = Q**np.arange(dim)
    ids = np.full(Q**dim,-1,dtype=np.int32)
    ids[pts@radix] = np.arange(n)
    roots = []
    for v in pts:
        if kind=="U":
            dual = bar[v]
        else:
            h = dim//2
            dual = np.r_[neg[v[h:]],v[:h]]
        pairing = np.zeros(n,dtype=int)
        for a,col in zip(dual,pts.T):
            pairing = A[pairing,T[a,col]]
        for k in scalars:
            w = A[pts,T[T[k,pairing][:,None],v]]
            w = T[w,inv[w[np.arange(n),np.argmax(w!=0,axis=1)]][:,None]]
            g = ids[w@radix]
            assert np.array_equal(np.sort(g),np.arange(n))
            roots.append(g)
    rng = Random(4000+expected)
    gs = []
    for i in range(10):
        g = np.arange(n)
        for _ in range(19+i):
            g = roots[rng.randrange(len(roots))][g]
        gs.append(g.astype(np.uint8))
        if i:
            G = PermutationGroup([Permutation(r.tolist()) for r in gs])
            if G.order()==expected:
                return G, np.array(gs)
    raise AssertionError(("generator order", G.order(),expected))

def screen(name,G,gs):
    order = int(G.order())
    n = gs.shape[1]
    levs = [np.array([t.array_form for t in L.values()],dtype=np.uint8)
            for L in G.basic_transversals]
    base = np.array(G.base)
    assert n**len(base)<=2**64, (name,n,base)
    hs = np.argsort(gs,axis=1)
    cols = np.unique(np.r_[base,hs[:,base].ravel()])
    bc = np.searchsorted(cols,base)
    E = cols[None,:].astype(np.uint8)
    for L in reversed(levs):
        Y = np.empty((len(L)*len(E),len(cols)),dtype=np.uint8)
        for i,t in enumerate(L):
            Y[i*len(E):(i+1)*len(E)] = t[E]
        E = Y
    assert len(E)==order
    def keys(a):
        v = np.zeros(len(a),dtype=np.uint64)
        for col in a.T:
            v *= n
            v += col
        return v
    raw = keys(E[:,bc])
    ix = np.argsort(raw).astype(np.int32)
    sk = raw[ix]
    assert np.all(sk[:-1]<sk[1:])
    def lookup(a):
        k = keys(a)
        j = np.searchsorted(sk,k)
        assert np.array_equal(sk[j],k)
        return ix[j]
    edges = np.empty((order,len(gs)),dtype=np.int32)
    for j,(g,h) in enumerate(zip(gs,hs)):
        edges[:,j] = lookup(g[E[:,np.searchsorted(cols,h[base])]])
    graph = csr_matrix((np.ones(edges.size,dtype=bool),edges.ravel(),
                        np.arange(0,edges.size+1,len(gs),dtype=np.int32)),
                       shape=(order,order))
    nc,lab = connected_components(graph,directed=True,connection="strong")
    sizes = np.bincount(lab)
    reps = np.unique(lab,return_index=True)[1]
    def elt(i):
        x = np.arange(n)
        for L in reversed(levs):
            i,j = divmod(i,len(L))
            x = L[j][x]
        return x
    def ordperm(x):
        seen = set()
        o = 1
        for i in range(n):
            if i not in seen:
                j,k = i,0
                while j not in seen:
                    seen.add(j)
                    j,k = int(x[j]),k+1
                o = lcm(o,k)
        return o
    small = Counter()
    for a in np.flatnonzero(sizes<=512):
        x = elt(int(reps[a]))
        assert np.array_equal(x[base],E[reps[a],bc])
        o = ordperm(x)
        if o==3 or o%3:
            continue
        z = x[x[x]]
        d = int(sizes[lab[lookup(z[base][None,:])[0]]])
        s = int(sizes[a])
        small[o,s,d] += 1
        if s==4*d:
            C = [elt(int(i)) for i in np.flatnonzero(lab==a)]
            B = [y for y in C if np.array_equal(y[y[y]],z)]
            assert len(B)==4
            row = {y[x[np.argsort(y)]].tobytes() for y in C}
            fixedblocks = sum(np.array_equal(x[t],t[x]) for t in
                              (elt(int(i)) for i in np.flatnonzero(lab==lab[lookup(z[base][None,:])[0]])))
            print("FIBER FOUR:",name,"element order",o,"block degree",d,
                  "fixed blocks",fixedblocks,"distinct row entries",len(row),"of",s,
                  "x",x.tolist(),flush=True)
    print(name,"order",order,"number of classes",nc,"smallest nonidentity class",
          min(sizes[sizes>1]),"(order,class size,cube class size):multiplicity",
          dict(sorted(small.items())),flush=True)

for name,kind,dim,q,p,poly,order in [
    ("PSU3(3)","U",3,3,3,[1,0,1],6048),
    ("PSU3(4)","U",3,4,2,[1,1,0,0,1],62400),
    ("PSU3(5)","U",3,5,5,[2,0,1],126000),
    ("PSp4(3)","Sp",4,3,3,[0,1],25920),
    ("Sp4(4)","Sp",4,4,2,[1,1,1],979200),
    ("Sp6(2)","Sp",6,2,2,[0,1],1451520),
]:
    G,gs = classical(kind,dim,q,p,poly,order)
    screen(name,G,gs)
```
