```python
from itertools import product
from math import comb
from time import monotonic
import numpy as np

P = 4305482709
pc = np.array([i.bit_count() for i in range(64)], dtype=np.int16)
pref = [(1 << j)-1 for j in range(7)]
down = [[u for u in range(64) if pc[u] == pc[z] and
         all(pc[u&m] >= pc[z&m] for m in pref)] for z in range(64)]
tr = np.array([[min((u&v).bit_count() for u in down[z] for v in down[y])
                for y in range(64)] for z in range(64)], dtype=np.int16)
def conflicts(x,Y):
    a,z,b = x
    c,y,d = Y
    t = tr[z,y]
    return ((np.maximum(5-a-c,0)+t+np.maximum(b+d-25,0)<2) |
            (np.maximum(a+c-5,0)+6-pc[z]-pc[y]+t+np.maximum(25-b-d,0)<6))
C = np.array(list(product(range(6),range(64),range(26))),dtype=np.int16)
C = C[~conflicts(C.T,C.T)]
a,z,b = C.T
W = np.array([comb(5,int(i))*comb(25,int(j)) for i,j in zip(a,b)],dtype=np.int64)
lv = a > pc[z&7]
rv = b > 11-pc[z&56]
A = ~lv & ~rv
assert int(W[A].sum()) == P
B = np.array([conflicts(c,C.T) for c in C])
assert not B.diagonal().any()
start = monotonic()

def bitrow(arr):
    return int.from_bytes(np.packbits(arr,bitorder="little").tobytes(),"little")
def bits(x):
    while x:
        k=x&-x
        yield k.bit_length()-1
        x^=k

def study(label,mask,target,left):
    ix=np.flatnonzero(mask)
    G=B[np.ix_(ix,ix)]
    packed=np.packbits(G,axis=1)
    key=np.ascontiguousarray(packed).view(np.dtype((np.void,packed.shape[1]))).ravel()
    _,rep,inv=np.unique(key,return_index=True,return_inverse=True)
    rep=rep.ravel(); inv=inv.ravel()
    npv=len(rep)
    vals=np.zeros(npv,dtype=np.int64)
    np.add.at(vals,inv,W[ix])
    adj0=G[np.ix_(rep,rep)]
    # Ascending conflict-degree order gives long conflict cliques while
    # covering the vertices that are hardest to place first.
    order=np.lexsort((-vals,adj0.sum(axis=1)))
    oldnew=np.argsort(order)
    adj=[bitrow(r) for r in adj0[np.ix_(order,order)]]
    w=vals[order].tolist()
    allv=(1<<npv)-1
    def weight(m):
        return sum(w[i] for i in bits(m))
    def cover(m,stop=P):
        r=w.copy()
        value=0; count=0
        while m:
            avail=m; clique=[]
            while avail:
                i=(avail&-avail).bit_length()-1
                clique.append(i)
                avail &= adj[i]
            v=min(r[i] for i in clique)
            value+=v; count+=1
            if value>stop: return value,count,False
            for i in clique:
                r[i]-=v
                if r[i]==0: m^=1<<i
        return value,count,True
    def anchors(condition):
        marks=set(oldnew[inv[condition[ix]]].tolist())
        # For a maximum family containing some marked cell, one can
        # include a marked class whose conflict neighborhood is minimal.
        mins=[]
        for i in sorted(marks,key=lambda j:(adj[j].bit_count(),j)):
            if not any((adj[j]&~adj[i])==0 for j in mins):
                mins.append(i)
        return mins
    raw=weight(allv)
    val,cnt,complete=cover(allv,raw)
    print(label,"cells/classes/weight",len(ix),npv,raw,
          "root integer clique cover",val,cnt,flush=True)
    if target is None: return
    anchors0=anchors(target)
    samples=[]; unresolved=[]; easy=0
    for i in anchors0:
        region=allv & ~adj[i]
        h=weight(region)
        if h<=P:
            easy+=1
            samples.append(h)
            continue
        u,n,ok=cover(region)
        if not ok:
            unresolved.append(i)
        else:
            samples.append(u)
    ids=[tuple(map(int,C[ix[rep[order[i]]]])) for i in unresolved]
    print(" anchor condition:",left,"minimal anchors",len(anchors0),
          "raw-weight prunes",easy,"cover prunes",len(samples)-easy,
          "largest verified bound",max(samples,default=0),
          "unclosed",len(ids),"representatives",ids[:24],
          "seconds",round(monotonic()-start,1),flush=True)

study("all shifted cells", np.ones(len(C),dtype=bool), b>=13, "b>=13")
study("b<=12", b<=12, lv, "violates designated eight-block intersection cap")
study("b<=12, no left-cap violation", (b<=12)&~lv, rv, "outside benchmark")
```
