```python
from itertools import combinations
from collections import Counter
from math import comb
import numpy as np

def scan(n):
    # Window entry g[i-1] is the signed index of g(e_i).
    # (i,j,h) swaps e_i and h*e_j; h=+1 labels e_i-e_j.
    labels = [(i,j,h) for i,j in combinations(range(1,n+1),2) for h in (1,-1)]
    maps = np.tile(np.arange(-n,n+1,dtype=np.int16), (len(labels),1))
    for r,(i,j,h) in enumerate(labels):
        for k in (1,-1):
            maps[r,n+k*i], maps[r,n+k*j] = k*h*j, k*h*i
    simple = [labels.index((i,i+1,1)) for i in range(1,n)] + [labels.index((n-1,n,-1))]

    def key(a):
        return tuple(sorted(map(int,a[:3]), key=abs))
    def length(a):
        # Count negative images of all e_i-e_j and e_i+e_j, i<j.
        ans = np.zeros(a.shape[:-1],dtype=np.int16)
        for i,j in combinations(range(n),2):
            u,v = a[...,i],a[...,j]
            ans += np.where(np.abs(u)>np.abs(v), 1, 2*(u<0))
        return ans

    # A shortest simple-generator path to an orbit point gives its minimal lift.
    V = [np.arange(1,n+1,dtype=np.int16)]
    ix = {key(V[0]):0}
    parent = [None]
    for b,v in enumerate(V):
        for r in simple:
            sv = maps[r,v+n]
            c = key(sv)
            if c not in ix:
                ix[c] = len(V)
                parent.append((b,r))
                V.append(sv)
    V = np.array(V)
    N = len(V)
    assert N == 8*comb(n,3)
    wj = np.array([3,2,1]+[-i for i in range(4,n+1)],dtype=np.int16)
    if (n-3)%2:
        wj[-1] *= -1
    L = V[:,np.abs(wj)-1]*np.sign(wj)
    ell, depth = length(L), length(V)
    assert np.all(ell == depth + 3 + (n-3)*(n-4))

    prod = maps[:,L+n].transpose(1,0,2)
    dst = np.array([[ix[key(y)] for y in row] for row in prod],dtype=np.int16)
    idx = np.arange(N)
    assert np.all(dst[dst,np.arange(len(labels))] == idx[:,None])
    plen = length(prod)
    up = plen > ell[:,None]
    eligible = up & np.all(prod == L[dst],axis=-1)
    support = np.array([sum(1 << (abs(int(a))-1) for a in v[:3]) for v in V])
    flip = (support[:,None] == support[dst]) & (dst != idx[:,None])
    rejected = up & flip & ~eligible

    # Subwords of s*v either omit s or act by s on a subword of v.
    below = np.zeros((N,N),dtype=bool)
    below[0,0] = True
    for b,(a,r) in enumerate(parent[1:],1):
        assert depth[b] == depth[a]+1
        below[b] = below[a] | below[a,dst[:,r]]
    assert np.all(below.diagonal()) and below[np.argmax(depth)].all()
    assert np.all(~up | below[dst,idx[:,None]])

    counts, hist, decisive_hist = Counter(), Counter(), Counter()
    best = {}
    for w,ideal in enumerate(below):
        inside = ideal[dst]
        degree = inside.sum(axis=1)
        assert np.all(degree[ideal]>=ell[w]) and degree[w]==ell[w]
        zero = ideal & (degree==ell[w])
        pos = ideal & (degree>ell[w])
        decisive = zero & below[pos].any(axis=0)
        pos_target = pos[dst]
        num = (eligible & pos_target).sum(axis=1)
        trigger = zero & (rejected & pos_target).any(axis=1)
        assert not (trigger & ~decisive).any()
        counts.update({
            "comparable":int(ideal.sum()), "zero":int(zero.sum()),
            "zero_with_rejected_up_flip":int((zero & (rejected & inside).any(axis=1)).sum()),
            "zero_with_positive_up_flip":int((zero & (up & flip & pos_target).any(axis=1)).sum()),
            "zero_with_positive_rejected_up_flip":int(trigger.sum()),
            "zero_with_positive_witness":int(decisive.sum()),
            "lookup_failures":int((decisive & (num==0)).sum())
        })
        hist.update(map(int,num[trigger]))
        decisive_hist.update(map(int,num[decisive]))
        for tag,mask in (("trigger",trigger),("failure",decisive & (num==0)),
                         ("decisive",decisive)):
            ids = np.flatnonzero(mask)
            if ids.size:
                c = int(ids[np.argmin(num[ids])])
                score = (int(num[c]),int(ell[w]),int(ell[c]),w,c)
                if tag not in best or score < best[tag]:
                    best[tag] = score

    print("D",n,"tops",N,"labels",len(labels),"counts",dict(counts))
    print("positive eligible neighbor histogram: trigger",dict(sorted(hist.items())),
          "all decisive",dict(sorted(decisive_hist.items())))
    if not best:
        return
    tag = next(t for t in ("failure","trigger","decisive") if t in best)
    _,_,_,w,c = best[tag]
    ideal = below[w]
    degree = ideal[dst].sum(axis=1)
    pos = ideal & (degree>ell[w])
    def window(v):
        return tuple(map(int,v))
    print("example",tag,"x",window(L[c]),"w",window(L[w]),
          "lengths",(int(ell[c]),int(ell[w])),"degree_x",int(degree[c]))
    rr = np.flatnonzero(rejected[c] & pos[dst[c]])
    if rr.size:
        r = int(rr[0])
        print("rejected flip",labels[r],"z",window(prod[c,r]),
              "length",int(plen[c,r]),"degree",int(degree[dst[c,r]]))
    else:
        z = int(np.flatnonzero(pos & below[:,c])[0])
        print("positive z",window(L[z]),"length",int(ell[z]),"degree",int(degree[z]))
    print("ALL eligible upward products <=w as (label,length,degree):",
          [(labels[r],int(plen[c,r]),int(degree[dst[c,r]]))
           for r in np.flatnonzero(eligible[c] & ideal[dst[c]])],flush=True)

for n in (8,9,10):
    scan(n)
```
