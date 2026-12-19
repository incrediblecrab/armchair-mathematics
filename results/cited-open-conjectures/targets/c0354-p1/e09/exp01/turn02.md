```python
from collections import Counter
from fractions import Fraction
from math import comb
import numpy as np

def L(n, r):
    return sum(comb(n, k) for k in range(r+1))

layers = [(a,b) for a in range(5) for b in range(5-a)]
caps = np.array([2048,772,352,112,22,772,220,74,18,352,74,14,112,18,22])
top = [None] + [(r,(1 << (2*r+e))-1,5-r) for r in range(6) for e in range(2)]
masks = np.arange(2048)
pop = np.array([s.bit_count() for s in range(2048)], dtype=np.int8)
H = np.zeros((2048,2048), dtype=np.int8)
for j in range(1,12):
    z = pop[masks & ((1<<j)-1)]
    np.maximum(H, z[:,None]+z-j, out=H)

V = [(a,int(s),b) for a,b in layers
     for s in masks[H.diagonal() >= np.maximum(2*a,2*pop+2*b-11)]]
A,S,B = np.asarray(V, dtype=np.int16).T
K = pop[S]+B
I = np.array([layers.index((a,b)) for a,s,b in V])
n = len(V)
eligible = [np.ones(n,dtype=bool)]
for a,s,b in top[1:]:
    eligible.append(H[s,S] >= np.maximum(A+a,K+s.bit_count()+b-11))
bc = np.stack([np.minimum(caps,np.bincount(I[e],minlength=15)) for e in eligible])
deg = np.empty(n,dtype=int)

def conflicts(ix, iy):
    return H[S[ix,None],S[iy]] < np.maximum(A[ix,None]+A[iy], K[ix,None]+K[iy]-11)

indices = np.arange(n)
for h in range(0,n,96):
    ix = indices[h:h+96]
    deg[ix] = conflicts(ix,indices).sum(axis=1)
print("lower vertices, incompatible edges",n,int(deg.sum())//2,flush=True)

def splits(p,q):
    return tuple(2*L(p+2*r,r)*L(q+10-2*r,5-r) for r in range(6))

def weights(p,q):
    return [comb(p,a)*comb(q,b) for a,b in layers]

def extras(p,q):
    return [0]+[comb(p,a)*comb(q,b) for a,s,b in top[1:]]

def tie(pq):
    p,q = pq
    x,y = sorted(splits(p,q),reverse=True)[:2]
    return Fraction(x-y,x),q,p

pairs = []
for q in range(2,62):
    for p in range(2,min(q,44)+1):
        ex = np.array(extras(p,q))
        u = bc @ weights(p,q) + ex
        u[1:][ex[1:]==0] = 0
        if u.max() > max(splits(p,q)):
            pairs.append((p,q))
pairs.sort(key=tie)
assert len(pairs)==1204
W = np.array([weights(p,q) for p,q in pairs],dtype=np.int64)
E = np.array([extras(p,q) for p,q in pairs],dtype=np.int64)
bench = np.array([max(splits(p,q)) for p,q in pairs],dtype=np.int64)
UB = W @ bc.T + E
UB[:,1:] *= E[:,1:]!=0
order = np.argsort(-W,axis=1,kind="stable")
sortedw = np.take_along_axis(W,order,axis=1)
deltas = sortedw - np.pad(sortedw[:,1:],((0,0),(0,1)))
prefix = np.bitwise_or.accumulate(1<<order,axis=1)
universe = (1<<15)-1

def rank_table(hist, cap):
    # For D a union of layers: every clique in D uses at most cov[D]
    # classes. Dropping layer i from D costs at most cap[i] vertices.
    size = int(hist.sum())
    z = hist.copy()
    for i in range(15):
        v = z.reshape(-1,2,1<<i)
        v[:,1] += v[:,0]
    bound = size-z[::-1]
    for i in range(15):
        v = bound.reshape(-1,2,1<<i)
        np.minimum(v[:,1],v[:,0]+cap[i],out=v[:,1])
    return bound

def asbits(z):
    return int.from_bytes(np.packbits(z,bitorder="little").tobytes(),"little")

def partitions(o, conflict, branch):
    rem = asbits(eligible[branch][o])
    hist = np.zeros(1<<15,dtype=np.int32)
    while rem:
        choices = rem
        signature = 0
        while choices:
            bit = choices & -choices
            k = bit.bit_length()-1
            rem ^= bit
            signature |= 1<<int(I[o[k]])
            choices &= conflict[k] & rem
        hist[signature] += 1
    return hist

def witness(v,w):
    a,s,b=v
    x,u,y=w
    h=max(a+x,s.bit_count()+u.bit_count()+b+y-11)
    return any((s & ((1<<j)-1)).bit_count()+(u & ((1<<j)-1)).bit_count()-j >= h
               for j in range(12))

def report_if_win(p,q,verts):
    score=sum(comb(p,a)*comb(q,b) for a,s,b in verts)
    prod=splits(p,q)
    if score <= max(prod):
        return
    assert len(set(verts))==len(verts)
    for i,v in enumerate(verts):
        assert all(witness(v,w) for w in verts[i:])
    print("COUNTEREXAMPLE n,p,q",11+p+q,p,q,"weight",score,"all splits",prod,
          "verified unordered pairs including self",len(verts)*(len(verts)+1)//2,
          "types (a,S-mask with bit 0 first,b)",verts,flush=True)
    raise SystemExit

freq=Counter(tuple(map(int,row)) for row in order)
orders=[]
for row in [*order[:4],*(order[pairs.index(pq)] for pq in [(2,3),(2,5),(3,7)]
                         if pq in pairs),*(o for o,_ in freq.most_common())]:
    key=tuple(map(int,row))
    if key not in orders:
        orders.append(key)
orders=orders[:24]
print("distinct parameter orders, selected",len(freq),len(orders),flush=True)

greedy_best={}
for it,layer_order in enumerate(orders):
    pos=np.argsort(layer_order)
    # Within each weight layer, first take vertices having few incompatible
    # neighbors; these are hardest to place in nonsingleton classes.
    o=np.lexsort((S,deg,pos[I]))
    conflict=[]
    for h in range(0,n,96):
        adj=conflicts(o[h:h+96],o)
        conflict.extend(int.from_bytes(row.tobytes(),"little")
                        for row in np.packbits(adj,axis=1,bitorder="little"))
    for t in range(13):
        if not np.any(UB[:,t]>bench):
            continue
        hist=partitions(o,conflict,t)
        rank=rank_table(hist,bc[t])
        u=(rank[prefix]*deltas).sum(axis=1)+E[:,t]
        if t:
            u[E[:,t]==0]=0
        UB[:,t]=np.minimum(UB[:,t],u)
    if it<8:
        for i in range(min(12,len(pairs))):
            p,q=pairs[i]
            positive=W[i,I[o]]>0
            for t in range(13):
                if t and E[i,t]==0:
                    continue
                choices=asbits(positive & eligible[t][o])
                selected=[] if not t else [top[t]]
                while choices:
                    bit=choices & -choices
                    k=bit.bit_length()-1
                    selected.append(V[o[k]])
                    choices &= ~(bit|conflict[k])
                score=sum(comb(p,a)*comb(q,b) for a,s,b in selected)
                greedy_best[p,q]=max(greedy_best.get((p,q),0),score)
                if score>bench[i]:
                    report_if_win(p,q,selected)
    if (it+1)%6==0 or it+1==len(orders):
        print("partitions per active branch",it+1,"unresolved pairs/branches",
              int((UB.max(axis=1)>bench).sum()),int((UB>bench[:,None]).sum()),flush=True)

bad=UB>bench[:,None]
print("remaining counts by branch",bad.sum(axis=0).tolist())
print("closest product ties: p,q,B,greedy feasible,U0,Umax")
for i in range(12):
    print(*pairs[i],int(bench[i]),greedy_best[pairs[i]],int(UB[i,0]),int(UB[i].max()))
hard=[(pairs[i],tuple(map(int,np.flatnonzero(bad[i])))) for i in np.flatnonzero(bad.any(axis=1))]
print("remaining p ranges by q: q,min_p,max_p,count")
for q in sorted({q for (p,q),t in hard}):
    pp=[p for (p,z),t in hard if z==q]
    print(q,min(pp),max(pp),len(pp))
print("first remaining near ties (p,q):branches",hard[:24])
```
