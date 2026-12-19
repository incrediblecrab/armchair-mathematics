```python
from itertools import product
from math import comb
from hashlib import sha256
from struct import pack
import numpy as np

# Disjoint shifts need not commute on families. Recheck the upper bound
# without that assumption. Compress only triples (i, middle, k-1-i).
# On a triple, each fixed-rank shift order is a chain, so compression to
# its initial segment is achieved by ordinary shifts and commutes with
# reversed complementation. Alternate these triple compressions and the
# two block-pair polarizations to stability; every change moves ones left.
def run(m):
    k = 13 - 2*m
    mid = k//2
    full = (1 << k)-1
    moves = [(a,b) for i in range(mid)
             for a,b in ((i,mid),(mid,k-1-i),(i,k-1-i))]
    def closure(z):
        found = {z}
        todo = [z]
        while todo:
            u = todo.pop()
            for a,b in moves:
                if not (u>>a)&1 and (u>>b)&1:
                    v = u ^ (1<<a) ^ (1<<b)
                    if v not in found:
                        found.add(v)
                        todo.append(v)
        return sorted(found)
    def dual(z):
        return full ^ int(f"{z:0{k}b}"[::-1],2)
    cl = [closure(z) for z in range(1<<k)]
    for z in range(1<<k):
        assert set(cl[dual(z)]) == {dual(a) for a in cl[z]}
    bi = np.array([[min((a&b).bit_count() for a in ca for b in cb)
                    for cb in cl] for ca in cl],dtype=np.int16)
    traces = list(product(range(m+1),range(1<<k),range(m+1)))
    ix = {v:i for i,v in enumerate(traces)}
    l,b,r = np.array(traces,dtype=np.int16).T
    th = np.array([ix[m-z,dual(u),m-a] for a,u,z in traces])
    # At block-polarization stability, an unsorted count pair forces its
    # sorted mate, independently of the trace. Both outer orientations
    # cannot occur: the dual of the swapped one can be disjoint outside
    # the 13 middle positions and meet the original in at most six there.
    lr = [(l,r),(np.maximum(l,r),np.minimum(l,r))]
    I = bi[b[:,None],b] + np.minimum.reduce([
        np.maximum(0,a[:,None]+c-m)+np.maximum(0,z[:,None]+v-m)
        for a,z in lr for c,v in lr])
    rank = l+r+np.array([u.bit_count() for _,u,_ in traces],dtype=np.int16)
    assert np.array_equal(I[th[:,None],th],13-rank[:,None]-rank+I)
    X,Y,J = np.where(np.ones((25,25,len(traces)),dtype=bool))
    keep = (X>=Y)&((b[J] & (1<<mid))==0)
    X,Y,J = (v[keep].astype(np.int16) for v in (X,Y,J))
    R = X+Y+rank[J]
    def passing(x,y,j,n,v,w,i,s):
        z = np.maximum(0,x+v-24)+np.maximum(0,y+w-24)+I[j,i]
        return (z>=12)&(61-n-s+z>=12)
    keep = (passing(X,Y,J,R,X,Y,J,R)&
            passing(X,Y,J,R,24-Y,24-X,th[J],61-R))
    X,Y,J,R = (v[keep] for v in (X,Y,J,R))
    W = np.array([comb(24,int(x))*comb(24,int(y))*comb(m,int(l[j]))*comb(m,int(r[j]))
                  for x,y,j in zip(X,Y,J)],dtype=np.int64)
    left = X+l[J]+np.array([(int(u)&((1<<mid)-1)).bit_count() for u in b[J]])
    B = (left>=21)&(R-left<=9)
    base,out = np.flatnonzero(B),np.flatnonzero(~B)
    H0 = int(W[base].sum())
    assert H0 == 22964087**2
    def conflict(g,h):
        return ~(passing(X[g],Y[g],J[g],R[g],X[h],Y[h],J[h],R[h]) &
                 passing(X[g],Y[g],J[g],R[g],24-Y[h],24-X[h],th[J[h]],61-R[h]))
    print("m, singleton shifts, survivors, anchors, outsiders, outsider weight:",
          m,moves,len(W),len(base),len(out),int(W[out].sum()),flush=True)
    cost = np.zeros(len(out),dtype=np.int64)
    od = np.zeros(len(out),dtype=np.int32)
    deg = np.zeros(len(base),dtype=np.int64)
    for i,g in enumerate(base):
        C = conflict(g,out)
        cost[C] += W[g]
        od += C
        deg[i] = W[out[C]].sum()
    assert cost.min()>0
    def bits(a):
        return int.from_bytes(np.packbits(a,bitorder="little").tobytes(),"little")
    oo = np.lexsort((out,-W[out],od,cost))
    out = out[oo]
    base = base[np.lexsort((base,deg))]
    cn = [bits(conflict(g,out)) for g in out]
    bn = [bits(conflict(g,out)) for g in base]
    demands = list(map(int,W[out]))
    active = (1<<len(out))-1
    digest = sha256()
    groups = pairchecks = total = 0
    for g,neighbors in zip(base,bn):
        rem = int(W[g])
        while rem:
            avail = active & neighbors
            chosen = []
            while avail:
                i = (avail & -avail).bit_length()-1
                chosen.append(i)
                avail &= cn[i]
            z = min([rem]+[demands[i] for i in chosen])
            ids = [int(g)]+[int(out[i]) for i in chosen]
            for a in range(1,len(ids)):
                prior = np.array(ids[:a])
                assert conflict(ids[a],prior).all() and conflict(prior,ids[a]).all()
            digest.update(pack("<QI",z,len(ids))+pack("<"+"I"*len(ids),*ids))
            groups += 1
            pairchecks += len(ids)*(len(ids)-1)//2
            total += z
            rem -= z
            for i in chosen:
                demands[i] -= z
                if not demands[i]:
                    active ^= 1<<i
    assert total == H0
    print("groups, rechecked pairs, cover weight, residual vertices/weight, SHA256:",
          groups,pairchecks,total,active.bit_count(),sum(demands),digest.hexdigest(),flush=True)

for m in (5,4):
    run(m)
```
