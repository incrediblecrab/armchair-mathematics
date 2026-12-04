```python
from itertools import product
from math import comb
from time import monotonic
from collections import Counter
import numpy as np
from scipy.sparse import coo_matrix
from scipy.sparse.csgraph import maximum_flow, breadth_first_order

P = 4305482709
pc = np.array([i.bit_count() for i in range(64)], dtype=np.int16)
down = [[u for u in range(64) if pc[u] == pc[z] and all(
    pc[u & ((1<<k)-1)] >= pc[z & ((1<<k)-1)] for k in range(1,7))]
    for z in range(64)]
tr = np.array([[min((u&v).bit_count() for u in down[z] for v in down[y])
                for y in range(64)] for z in range(64)],dtype=np.int16)

def bad(x,Y,t,D=6,R=25):
    a,z,b = x
    c,y,d = Y
    return ((np.maximum(5-a-c,0)+t+np.maximum(b+d-R,0)<2) |
            (np.maximum(a+c-5,0)+D-pc[z]-pc[y]+t+np.maximum(R-b-d,0)<6))

# Turn 2 closed every family with b>=13. Keep every remaining cell.
C = np.array(list(product(range(6),range(64),range(13))),dtype=np.int16)
C = C[~bad(C.T,C.T,tr[C[:,1],C[:,1]])]
a,z,b = C.T
W = np.array([comb(5,int(i))*comb(25,int(j)) for i,j in zip(a,b)],dtype=np.int64)
lv = a>pc[z&7]
A = ~lv & (b<=11-pc[z&56])
B = np.array([bad(c,C.T,tr[c[1],z]) for c in C])
assert not B.diagonal().any() and not B[np.ix_(A,A)].any() and W[A].sum()==P

packed = np.ascontiguousarray(np.packbits(B,axis=1))
key = packed.view(np.dtype((np.void,packed.shape[1]))).ravel()
_,rep,inv = np.unique(key,return_index=True,return_inverse=True)
inv=inv.ravel()
G=B[np.ix_(rep,rep)]
n=len(rep)
vals=np.zeros(n,dtype=np.int64)
np.add.at(vals,inv,W)
assert np.all(A==A[rep][inv])
isA=A[rep]
def bitrow(r):
    return int.from_bytes(np.packbits(r,bitorder="little").tobytes(),"little")
def bits(m):
    while m:
        k=m&-m
        yield k.bit_length()-1
        m^=k
def mask(ids):
    return sum(1<<int(i) for i in ids)
adj=[bitrow(r) for r in G]
full=(1<<n)-1
v=vals.tolist()

# A merge witness is tested on actual (not shift-minimized) trace masks.
# OR over every cell pair in two classes, including diagonal pairs.
order=np.argsort(inv,kind="stable")
off=np.r_[0,np.flatnonzero(np.diff(inv[order]))+1]
witness=[]
for j in range(6):
    bit=1<<j
    Z=z & (63^bit)
    D=b+((z&bit)!=0)
    H=np.array([bad((aa,zz,bb),(a,Z,D),pc[zz&Z],5,26)
                for aa,zz,bb in zip(a,Z,D)])
    H &= ~B
    H=np.logical_or.reduceat(H[order],off,axis=0)
    H=np.logical_or.reduceat(H[:,order],off,axis=1)
    assert np.array_equal(H,H.T)
    witness.append([bitrow(r) for r in H])
print("fine cells, classes, oriented class-pairs witnessing each merge:",
      len(C),n,[sum(r.bit_count() for r in h) for h in witness],flush=True)

def cover(ids,order):
    ids=ids[order]
    h=[bitrow(r) for r in G[np.ix_(ids,ids)]]
    r=vals[ids].tolist()
    m=(1<<len(r))-1
    total=0
    while m:
        x=m
        clique=[]
        while x:
            i=(x&-x).bit_length()-1
            clique.append(i)
            x &= h[i]
        charge=min(r[i] for i in clique)
        total+=charge
        for i in clique:
            r[i]-=charge
            if not r[i]: m^=1<<i
    return total

def closure(ids):
    X=ids[~isA[ids]]
    Y=ids[isA[ids]]
    # Split endpoint capacities so SciPy never needs an int32 arc > 10^9+1.
    def pieces(idx):
        g=[]; w=[]
        for i in idx:
            k=v[i]
            while k:
                part=min(k,10**9)
                g.append(i); w.append(part); k-=part
        return np.array(g,dtype=int),np.array(w,dtype=np.int64)
    gx,wx=pieces(X); gy,wy=pieces(Y)
    x,y=np.nonzero(G[np.ix_(gx,gy)])
    nx,ny=len(gx),len(gy)
    s,t=nx+ny,nx+ny+1
    row=np.r_[np.full(nx,s),x,np.arange(nx,nx+ny)]
    col=np.r_[np.arange(nx),nx+y,np.full(ny,t)]
    cap=np.r_[wx,np.minimum(wx[x],wy[y])+1,wy]
    net=coo_matrix((cap,(row,col)),shape=(t+1,t+1)).tocsr()
    f=maximum_flow(net,s,t)
    residual=net-f.flow
    residual.eliminate_zeros()
    seen=breadth_first_order(residual,s,directed=True,return_predecessors=False)
    T=np.unique(gx[seen[seen<nx]])
    kept=Y[~G[np.ix_(T,Y)].any(axis=0)]
    U=int(vals[T].sum()+vals[kept].sum())
    assert U==int(vals[ids].sum())-int(f.flow_value)
    return U,T,kept

marked=sorted(set(inv[lv].tolist()),key=lambda i:(adj[i].bit_count(),i))
anchors=[]
for i in marked:
    if not any((adj[j]&~adj[i])==0 for j in anchors):
        anchors.append(i)
start=monotonic()
stats=Counter()
largest={}
def closed(kind,bound):
    stats[kind]+=1
    largest[kind]=max(largest.get(kind,0),bound)
def search(m,use_merge):
    if monotonic()-start>245: raise TimeoutError
    stats["nodes"]+=1
    ids=np.fromiter(bits(m),dtype=int)
    raw=int(vals[ids].sum())
    if raw<=P:
        closed("raw",raw); return
    if use_merge:
        for j,h in enumerate(witness):
            if not any(h[i]&m for i in ids):
                closed("merge"+str(j),P); return
    sub=G[np.ix_(ids,ids)]
    deg=sub.sum(axis=1)
    h=cover(ids,np.lexsort((-vals[ids],deg)))
    if h<=P:
        closed("degree cover",h); return
    wd=sub @ vals[ids]
    h=cover(ids,np.lexsort((-vals[ids],deg,wd)))
    if h<=P:
        closed("weighted-degree cover",h); return
    U,T,kept=closure(ids)
    if U<=P:
        closed("min cut",U); return
    tc=G[np.ix_(T,T)]
    if not tc.any():
        F=np.flatnonzero(np.isin(inv,np.r_[T,kept]))
        selected=F[~A[F]]
        retained=np.flatnonzero(A & ~B[selected].any(axis=0))
        whole=np.r_[selected,retained]
        assert not B[np.ix_(whole,whole)].any() and W[whole].sum()>P
        print("WIN size",int(W[whole].sum()),"T as (a,mask,b)",C[selected].tolist(),
              flush=True)
        raise SystemExit
    # i conflicts with another selected insertion. If any cell whose
    # neighborhood contains N(i) is taken, all of N(i) must be excluded.
    # Otherwise the entire dominated group can be excluded instead.
    best=None
    for i in T[tc.any(axis=1)]:
        nb=adj[i]&m
        dom=mask(k for k in ids if not (nb & ~adj[k]))
        d=sum(v[k] for k in bits(dom))
        e=sum(v[k] for k in bits(nb))
        score=(min(d,e),d*e)
        if best is None or score>best[0]: best=(score,dom,nb)
    _,dom,nb=best
    stats["branches"]+=1
    search(m&~nb,use_merge)
    search(m&~dom,use_merge)

try:
    for i in anchors:
        prev=stats.copy()
        search(full&~adj[i],True)
        print("closed anchor class",i,"representative",C[rep[i]].tolist(),
              dict(stats-prev),flush=True)
    print("ALL LEFT-VIOLATING REGIONS CLOSED",dict(stats),largest,flush=True)
    if any(k.startswith("merge") for k in stats):
        stats.clear(); largest.clear()
        for i in anchors: search(full&~adj[i],False)
        print("INDEPENDENT REPLAY WITHOUT MERGE BOUNDS",dict(stats),largest,flush=True)
except TimeoutError:
    print("TIME LIMIT: partial counts only",dict(stats),largest,flush=True)
```
