```python
from itertools import combinations
from hashlib import sha256
from time import monotonic
import numpy as np

graphs = [
    ([1,1,1,6,6,6,6,6],[164,84,11,196,162,81,42,25]),
    ([1,1,2,5,6,6,6,6],[138,69,50,49,140,76,162,81]),
    ([1,1,3,4,6,6,6,6],[138,69,50,49,140,76,162,81]),
    ([1,2,2,5,5,6,6,6],[134,81,41,84,42,148,138,97]),
    ([1,2,3,4,5,6,6,6],[134,73,49,50,76,140,146,97])]

for g,(w,rows) in enumerate(graphs,1):
    tick = monotonic()
    W = np.array(w,dtype=np.int16)
    A = np.array([[r>>j&1 for j in range(8)] for r in rows],dtype=np.int16)
    B = 1-A
    slack = int(W@A@W)//2-210
    rad = W.astype(np.int64)+1
    stride = np.cumprod([1,*rad[:-1]])
    ix = np.arange(rad.prod(),dtype=np.int32)
    L = ((ix[:,None]//stride)%rad).astype(np.int16)
    R = W-L
    k = L.sum(axis=1,dtype=np.int16)
    eL = ((L@A)*L).sum(axis=1)//2
    eR = ((R@A)*R).sum(axis=1)//2
    odd = [min(6,i,33-i) for i in range(33)]
    even = [min(6,i,32-i) for i in range(33)]
    assert sum(odd)+sum(even)==318
    minL = np.r_[0,np.cumsum(odd)]
    minR = np.r_[np.cumsum(even[::-1])[::-1],0]
    deficitL = np.maximum(0,minL[k] - (k*(k-1)//2-eL))
    deficitR = np.maximum(0,minR[k] - ((33-k)*(32-k)//2-eR))
    ok = deficitL+deficitR<=slack
    cheap = int(ok.sum())

    # Across any cut, on ANY a left vertices and b right vertices (a,b>=7),
    # at most 6(a+b)-36 cross edges can be blue. In the bipartite subgraph
    # longest inward prefix labels 2d+1 have at most b-d right terminals;
    # labels 2d have at most a-d left terminals. This gives the stated sum.
    # For fixed left counts U, the most violating right subset consists of
    # every type of positive coefficient in (blue_degree(U,t)-6).
    # Holding the right selection fixed, maximizing violation on the left
    # likewise takes whole types; a violation needs >=7 on BOTH sides.
    # Enumerate whole left types, explicitly enforcing >=7 on the right.
    for m in sorted(range(1,256),key=lambda m:(abs(sum(w[t] for t in range(8) if m>>t&1)-14),m)):
        ids = np.flatnonzero(ok & (k>=7) & (k<=26))
        I = [t for t in range(8) if m>>t&1]
        U = L[ids][:,I]
        a = U.sum(axis=1,dtype=np.int16)
        p = U @ B[I,:] - 6
        V = R[ids]
        # If fewer than seven vertices have positive coefficient,
        # their total cannot exceed 6(a-6); adding others cannot help.
        violation = (np.maximum(p,0)*V).sum(axis=1)>6*(a-6)
        ok[ids[(a>=7)&violation]] = False

    rect = int(ok.sum())
    # Moving one vertex from right to left: its two side-slot deficits
    # depend only on the current cut and its type. Charge these once,
    # and keep the minimum across all paths in the prefix-count lattice.
    before = L@B
    after = R@B-1
    cost = np.zeros_like(L)
    for t in range(8):
        cost[:,t] = np.maximum(0,np.array(odd+[0])[k]-before[:,t]) + \
                    np.maximum(0,np.array(even+[0])[k]-after[:,t])
    INF = 100
    fw = np.full(len(k),INF,dtype=np.int16)
    bw = fw.copy()
    fw[0] = 0
    bw[-1] = 0
    for p in range(33):
        ids = np.flatnonzero(ok & (k==p) & (fw<=slack))
        for t in range(8):
            src = ids[R[ids,t]>0]
            dst = src+stride[t]
            fw[dst] = np.minimum(fw[dst],fw[src]+cost[src,t])
    for p in reversed(range(33)):
        ids = np.flatnonzero(ok & (k==p))
        for t in range(8):
            src = ids[R[ids,t]>0]
            dst = src+stride[t]
            good = ok[dst] & (bw[dst]<=slack)
            src,dst = src[good],dst[good]
            bw[src] = np.minimum(bw[src],bw[dst]+cost[src,t])
    live = ok & (fw+bw<=slack)
    hist = np.bincount(k[live],minlength=34)
    print("graph",g,"slack",slack,"all/prefix-edge/rectangle/live cuts",
          len(k),cheap,rect,int(live.sum()),"best terminal cost capped",int(fw[-1]),
          "live histogram",hist.tolist(),"bitset SHA256",
          sha256(np.packbits(live,bitorder="little").tobytes()).hexdigest(),
          "seconds",round(monotonic()-tick,2),flush=True)

    # Count distinct orders passing these exact necessary tests, not assignments
    # of distinguishable names to twins. Python integers avoid overflow.
    if live[-1]:
        layer = {(0,0):1}
        for p in range(33):
            nxt = {}
            for (s,c),ways in layer.items():
                for t in range(8):
                    j = int(s+stride[t])
                    if not R[s,t] or not live[j]: continue
                    v = c+int(cost[s,t])
                    if v+bw[j]>slack: continue
                    key = (j,v)
                    nxt[key] = nxt.get(key,0)+ways
            layer = nxt
        print("graph",g,"orders passing cuts by total charged deficit",
              {c:n for (_,c),n in sorted(layer.items())},flush=True)
```
