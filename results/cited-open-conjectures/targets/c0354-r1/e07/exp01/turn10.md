```python
from itertools import combinations
from math import comb
from time import monotonic
from collections import Counter
import numpy as np
from scipy.sparse import coo_matrix
from scipy.sparse.csgraph import maximum_flow

P = 2470802868028531
start = monotonic()

def grouped(pat, w):
    keys, inv = np.unique(pat, axis=0, return_inverse=True)
    wt = np.zeros(len(keys), dtype=np.int64)
    np.add.at(wt, inv.ravel(), w)
    return keys, wt

def exact_flow(F, w, v):
    # Capacity scaling keeps scipy's int32 augmentations exact even
    # though the original capacities have up to 54 significant bits.
    n, m = F.shape
    src, dst = n+m, n+m+1
    i,j = np.nonzero(F)
    total = int(w.sum())
    D = coo_matrix((np.concatenate((w, np.full(len(i),2*total+2,np.int64),v)),
                    (np.concatenate((np.full(n,src),i,n+np.arange(m))),
                     np.concatenate((np.arange(n),n+j,np.full(m,dst))))),
                   shape=(dst+1,dst+1)).tocsr()
    ans = None
    value = 0
    for shift in range(8*((int(D.data.max()).bit_length()-1)//8), -1, -8):
        capacities = D.copy()
        capacities.data >>= shift
        if ans is not None:
            ans.data *= 256
            value *= 256
        else:
            ans = coo_matrix(D.shape,dtype=np.int64).tocsr()
        target = int((w >> shift).sum())
        while value < target:
            residual = capacities-ans
            assert not residual.nnz or residual.data.min()>=0
            limit = min(target-value, 1<<28)
            residual.data = np.minimum(residual.data,limit).astype(np.int32)
            # A single bottleneck on the super-source bounds total flow,
            # as well as each edge flow, by limit.
            from scipy.sparse import bmat, csr_matrix
            feed = csr_matrix(([limit],([0],[src])),shape=(1,dst+1),dtype=np.int32)
            graph = bmat([[residual,None],[feed,csr_matrix((1,1),dtype=np.int32)]],
                         format="csr",dtype=np.int32)
            aug = maximum_flow(graph,dst+1,dst)
            f = int(aug.flow_value)
            if f:
                ans = ans + aug.flow[:-1,:-1].astype(np.int64)
                value += f
            if f < limit:
                break
    assert 0<=value<=total
    return value

def test(cuts, lo, hi):
    ck = sorted({30,*cuts})
    edges = [0]+ck+[62]
    lens = np.diff(edges)
    counts = np.indices(tuple(int(n)+1 for n in lens),dtype=np.int16).reshape(len(lens),-1)
    H = np.cumsum(counts,axis=0,dtype=np.int16)
    r = H[-1]
    d = np.maximum(21,r-10)-H[ck.index(30)]
    w = np.ones(len(d),np.int64)
    for n,h in zip(lens,counts):
        w *= np.array([comb(int(n),a) for a in range(int(n)+1)],np.int64)[h]
    p = d<=0
    assert int(w[p].sum())==P
    selfok = np.zeros(len(d),bool)
    for k in cuts:
        selfok |= 2*H[ck.index(k)]-k >= np.maximum(12,2*r-50)
    o = (d>0)&(d<=2)&(r>=lo)&(r<=hi)&selfok
    raw = int(o.sum())
    if not raw:
        return 0,0,0,0,0

    # Uniform coupling across two endpoint profiles: in each consecutive
    # interval, take the outsider bits and the COMPLEMENT of the product
    # bits as initial segments of the same uniformly random permutation.
    # Their prefix-count difference is monotone within that interval.
    # Thus if all checkpoint excesses fail, the coupled FULL masks fail C.
    # Any fraction selected in an outsider profile forces at least that
    # fraction deleted in each neighboring product profile, irrespective
    # of where an outsider pair's own compatibility witness lies.
    threshold = np.maximum(12,r[o,None]+r[p]-50)
    F = np.ones(threshold.shape,bool)
    for j,k in enumerate(ck):
        F &= H[j,o,None]+H[j,p]-k < threshold
    # Cuts 0 and 62 cannot meet the threshold.
    wo = w[o]
    total = int(wo.sum())
    keep = F.any(axis=0)
    F,wp = F[:,keep],w[p][keep]
    all_loss = int(wp.sum())
    sig,v = grouped(np.packbits(F.T,axis=1),wp)
    F = np.unpackbits(sig,axis=1,count=raw).T
    sig,wo = grouped(np.packbits(F,axis=1),wo)
    F = np.unpackbits(sig,axis=1,count=len(v)).astype(bool)
    flow = exact_flow(F,wo,v)
    return total-flow,total,all_loss,raw,int(F.sum())

# An odd self-witness can be moved to an adjacent even cut: its excess
# is odd while the self threshold is even. The extreme even cuts are
# 12 and 50; cut 30 cannot be a self-witness for an outsider.
ks = tuple(k for k in range(12,51,2) if k!=30)
tests = list(combinations(ks,2))
for lo,hi,budget in [(29,33,138),(0,62,238)]:
    done = 0
    failures = []
    singles = []
    stats = Counter()
    for c in [(k,) for k in ks]+tests:
        if monotonic()-start>budget:
            break
        ub,add,all_loss,raw,ne = test(c,lo,hi)
        stats["raw profile occurrences"] += raw
        stats["compressed flow edges"] += ne
        if len(c)==1:
            singles.append((c[0],ub))
            if c==(32,):
                print("cut 32; ranks",lo,hi,"all-cones add/delete",add,all_loss,flush=True)
        else:
            done += 1
            if ub:
                failures.append((c,ub))
    print("ranks",lo,hi,"single cuts",len(singles),"unresolved singles",
          [t for t in singles if t[1]],"cut pairs",done,
          "pairs certified for arbitrary numbers of full-length generators",done-len(failures),
          "unresolved",failures,"stats",dict(stats),
          "elapsed",round(monotonic()-start,1),flush=True)
```
