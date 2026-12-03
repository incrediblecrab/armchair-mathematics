```python
from itertools import product
from math import comb
from hashlib import sha256
from struct import pack
import numpy as np

def folded_graph(m):
    # Work on F itself, putting 61 at the center of the singleton interval.
    # Polarize each equal-size pair of blocks: move a profile with more right
    # ones than left ones to its swapped profile if that profile is absent.
    # This preserves weight and feasibility: sorting two count pairs in the
    # same order increases their minimum intersection, by convex rearrangement.
    # If an unsorted profile remains, its sorted mate was already present, so
    # any new mixed-orientation pair is bounded by an old pair. Fixed ranks
    # give the same conclusion for omissions. Reversed complement commutes
    # with this polarization. For the 24-blocks, both orientations cannot
    # coexist: pair one with the reversed complement of the other to get zero
    # outer intersection and at most six common central points.
    #
    # Shift the singleton interval left. Symmetric outer adjacent shifts
    # commute; at the central triple use full rank-by-rank compression (the
    # shift order on each of its ranks is a chain). This composite commutes
    # with reversed complement. Repeat to stability. These operations preserve
    # block symmetry and can be iterated with the two polarizations.
    k = 13-2*m
    mid = k//2
    traces = list(product(range(m+1),range(1<<k),range(m+1)))
    ix = {v:i for i,v in enumerate(traces)}
    ntr = len(traces)
    l,b,r = np.array(traces,dtype=np.int16).T
    rev = [int(f"{j:0{k}b}"[::-1],2) for j in range(1<<k)]
    th = np.array([ix[m-z,((1<<k)-1)^rev[j],m-a] for a,j,z in traces])
    # Minimum intersection after all mandatory left shifts on singleton
    # coordinates, computed by enumerating the actual dominance closures.
    pref = [[(j & ((1<<i)-1)).bit_count() for i in range(k+1)] for j in range(1<<k)]
    cl = [[a for a in range(1<<k) if a.bit_count()==j.bit_count() and
           all(u>=v for u,v in zip(pref[a],pref[j]))] for j in range(1<<k)]
    bi = np.array([[min((a & z).bit_count() for a in cl[i] for z in cl[j])
                    for j in range(1<<k)] for i in range(1<<k)],dtype=np.int16)
    lr = [(l,r),(np.maximum(l,r),np.minimum(l,r))]
    central = bi[b[:,None],b] + np.minimum.reduce([
        np.maximum(0,a[:,None]+c-m)+np.maximum(0,z[:,None]+v-m)
        for a,z in lr for c,v in lr])
    rank = l+r+np.array([j.bit_count() for _,j,_ in traces],dtype=np.int16)
    # x,y are left and right outer ONE-counts here.
    X,Y,J=np.where(np.ones((25,25,ntr),bool))
    keep=(X>=Y)&((b[J] & (1<<mid))==0)
    X,Y,J=(v[keep].astype(np.int16) for v in (X,Y,J))
    R=X+Y+rank[J]
    def passing(x,y,j,rr,v,w,i,ss):
        inter=np.maximum(0,x+v-24)+np.maximum(0,y+w-24)+central[j,i]
        return (inter>=12)&(inter>=rr+ss-49)
    keep=(passing(X,Y,J,R,X,Y,J,R)&passing(X,Y,J,R,24-Y,24-X,th[J],61-R))
    X,Y,J,R=(v[keep] for v in (X,Y,J,R))
    W=np.array([comb(24,int(x))*comb(24,int(y))*comb(m,int(l[j]))*comb(m,int(r[j]))
                for x,y,j in zip(X,Y,J)],dtype=np.int64)
    left=X+l[J]+np.array([(int(v)&((1<<mid)-1)).bit_count() for v in b[J]])
    B=(left>=21)&(R-left<=9)
    base=int(W[B].sum())
    assert base==22964087**2
    def conflict(g,ho):
        return ~(passing(X[g],Y[g],J[g],R[g],X[ho],Y[ho],J[ho],R[ho]) &
                 passing(X[g],Y[g],J[g],R[g],24-Y[ho],24-X[ho],th[J[ho]],61-R[ho]))
    return X,Y,J,R,W,B,conflict

def cover(m):
    X,Y,J,R,W,B,conflict=folded_graph(m)
    base=np.flatnonzero(B)
    out=np.flatnonzero(~B)
    print("m",m,"strengthened self-survivors, base, out, outsider demand",
          len(B),len(base),len(out),int(W[out].sum()),flush=True)
    # Score the difficulty of covering each outsider by the total mass of
    # eligible anchors; give priority to those with the fewest options.
    cost=np.zeros(len(out),dtype=np.int64)
    deg=np.zeros(len(base),dtype=np.int64)
    od=np.zeros(len(out),dtype=np.int64)
    for it,g in enumerate(base):
        C=conflict(g,out)
        cost[C]+=W[g]
        deg[it]=np.sum(W[out],where=C)
        od+=C
    assert cost.min()>0
    def bits(a):
        return int.from_bytes(np.packbits(a,bitorder="little").tobytes(),"little")
    oo=np.lexsort((out,-W[out],od,cost))
    out=out[oo]
    base=base[np.lexsort((base,deg))]
    cn=[bits(conflict(g,out)) for g in out]
    bn=[bits(conflict(g,out)) for g in base]
    demands=list(map(int,W[out]))
    stats=[]
    active=(1<<len(out))-1
    digest=sha256()
    groups=pairchecks=0
    for g,neighbors in zip(base,bn):
        rem=int(W[g])
        while rem>0:
            avail=active & neighbors
            chosen=[]
            while avail:
                i=(avail & -avail).bit_length()-1
                chosen.append(i)
                avail &= cn[i]
            z=min([rem]+[demands[i] for i in chosen])
            rem-=z
            ids=[int(g)]+[int(out[i]) for i in chosen]
            for a,u in enumerate(ids):
                if a:
                    assert conflict(u,np.array(ids[:a])).all()
            digest.update(pack("<QI",z,len(ids))+pack("<"+"I"*len(ids),*ids))
            groups+=1
            pairchecks+=len(ids)*(len(ids)-1)//2
            for i in chosen:
                demands[i]-=z
                if not demands[i]:
                    active ^= 1<<i
    print("anchored cover: groups, pairs, residual vertices/weight, digest",
          groups,pairchecks,active.bit_count(),sum(demands),digest.hexdigest(),flush=True)
    if active:
        uns=[i for i in range(len(out)) if demands[i]]
        top=sorted(uns,key=lambda i:-demands[i])[:4]
        print("largest residuals (x,y,trace ID,remaining):",
              [(int(X[out[i]]),int(Y[out[i]]),int(J[out[i]]),demands[i]) for i in top],flush=True)

for m in (5,4):
    cover(m)
```
