```python
from math import comb
from itertools import product
import numpy as np
from scipy.sparse import coo_matrix
from scipy.sparse.csgraph import maximum_flow, breadth_first_order

P = 4305482709
pc = np.array([z.bit_count() for z in range(64)], dtype=np.int16)
K = 7
def kat(m,t):
    d = m - (m-t)%2
    return (1 << (m-d))*sum(comb(d,i) for i in range((d-t)//2+1))
products = [(kat(m,2)*kat(36-m,6),m) for m in range(2,31)]
print("best product and split:", max(products))
assert max(products)[0][0:] == () if False else max(products)[0] == P

# Shift only the six named trace coordinates. This preserves both properties,
# cardinality, and the symmetry on the other two blocks.
prefix = [(1<<i)-1 for i in range(1,7)]
down = [[u for u in range(64) if pc[u]==pc[z] and
         all(pc[u&m]>=pc[z&m] for m in prefix)] for z in range(64)]
tr = np.array([[min((u&v).bit_count() for u in down[z] for v in down[y])
                for y in range(64)] for z in range(64)], dtype=np.int16)
cells = np.array(list(product(range(6),range(64),range(26))), dtype=np.int16)
def minima(x,y,t):
    a,z,b = x
    c,v,d = y
    return (np.maximum(5-a-c,0)+t+np.maximum(b+d-25,0),
            np.maximum(a+c-5,0)+6-pc[z]-pc[v]+t+np.maximum(25-b-d,0))
a,z,b = cells.T
ii,oo = minima(cells.T,cells.T,pc[z])
print("raw cells; raw diagonal pass:", len(cells), np.count_nonzero((ii>=2)&(oo>=6)))
ii,oo = minima(cells.T,cells.T,tr[z,z])
cells = cells[(ii>=2)&(oo>=6)]
a,z,b = cells.T
w = np.array([comb(5,int(i))*comb(25,int(j)) for i,j in zip(a,b)],dtype=np.int64)
A = (a<=pc[z&K]) & (b<=11-pc[z&(63^K)])
ai,ti = np.flatnonzero(A),np.flatnonzero(~A)
assert int(w[A].sum())==P
bad = np.empty((len(cells),len(cells)),dtype=bool)
for i,(c,y,d) in enumerate(cells):
    ii,oo = minima((c,y,d),cells.T,tr[y,z])
    bad[i]=(ii<2)|(oo<6)
assert not bad.diagonal().any() and not bad[np.ix_(ai,ai)].any()
print("shifted viable, benchmark, outside; conflict edges:",
      len(cells),len(ai),len(ti),int(bad.sum())//2)
ba = bad[np.ix_(ti,ai)]
one = w[ti] - ba @ w[ai]
k = int(one.argmax())
print("best single shifted-cell relaxation:",tuple(map(int,cells[ti[k]])),
      "weight, neighbor cost, gain",int(w[ti[k]]),int(w[ti[k]]-one[k]),int(one[k]))

# Solve the closure relaxation with exact integer capacities. Twin nodes
# can be combined; split their weights if necessary to fit int32 arcs.
def twins(m):
    key=np.ascontiguousarray(np.packbits(m,axis=1))
    key=key.view(np.dtype((np.void,key.shape[1]))).ravel()
    _,rep,inv=np.unique(key,return_index=True,return_inverse=True)
    return rep,inv
def closure(ids):
    if not len(ids): return 0,np.empty(0,dtype=int),(0,0,0)
    B=ba[ids]
    rx,ix=twins(B)
    ry,iy=twins(B[rx].T)
    B=B[np.ix_(rx,ry)]
    def pieces(inv,weights):
        v=np.zeros(int(inv.max())+1,dtype=np.int64)
        np.add.at(v,inv,weights)
        groups=[]; weights=[]
        for i,k in enumerate(map(int,v)):
            while k:
                part=min(k,500000000)
                groups.append(i); weights.append(part); k-=part
        return np.array(groups),np.array(weights,dtype=np.int64)
    gx,wx=pieces(ix,w[ti[ids]])
    gy,wy=pieces(iy,w[ai])
    x,y=np.nonzero(B[np.ix_(gx,gy)])
    nx,ny=len(gx),len(gy)
    s,t=nx+ny,nx+ny+1
    row=np.r_[np.full(nx,s),x,np.arange(nx,nx+ny)]
    col=np.r_[np.arange(nx),nx+y,np.full(ny,t)]
    cap=np.r_[wx,wx[x]+1,wy]
    G=coo_matrix((cap,(row,col)),shape=(t+1,t+1)).tocsr()
    f=maximum_flow(G,s,t)
    residual=G-f.flow
    residual.eliminate_zeros()
    seen=breadth_first_order(residual,s,directed=True,return_predecessors=False)
    seen=seen[seen<nx]
    sel=ids[np.isin(ix,gx[seen])]
    gain=int(w[ti[sel]].sum()-w[ai][ba[sel].any(axis=0)].sum())
    assert gain==int(wx.sum())-int(f.flow_value)
    return gain,sel,(len(rx),len(ry),len(x))

extra = 1<<3
for label,ids in [
    ("all",np.arange(len(ti))),
    ("every insertion contains specified right trace bit",
     np.flatnonzero((z[ti]&extra)!=0)),
    ("every insertion uses that bit and violates left benchmark",
     np.flatnonzero(((z[ti]&extra)!=0)&(a[ti]>pc[z[ti]&K]))),
]:
    gain,sel,stats=closure(ids)
    T=ti[sel]
    conflicts=int(bad[np.ix_(T,T)].sum())//2
    print(label,": relaxation gain, selected cells, internal conflicts, flow graph:",
          gain,len(T),conflicts,stats,flush=True)
    if gain>0 and not conflicts:
        keep=ai[~ba[sel].any(axis=0)]
        F=np.r_[T,keep]
        assert not bad[np.ix_(F,F)].any() and int(w[F].sum())==P+gain
        print("WIN: outside cells (a, trace mask, b)",cells[T].tolist())
```
