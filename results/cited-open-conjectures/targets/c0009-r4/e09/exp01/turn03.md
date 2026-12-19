```python
from collections import Counter
from itertools import combinations
from pathlib import Path
from time import monotonic
import tempfile
import numpy as np

src, = Path(".").glob("anchor-level-survivors-*.npz")
data = np.load(src)
out = {}
start = monotonic()

def usable_ranks(W):
    # Even with every forward increasing edge blue, each rank must be attainable.
    seen0 = np.maximum.accumulate(W == 0, axis=1)
    seen1 = np.maximum.accumulate((W == 1) & seen0, axis=1)
    return (((W != 1) | seen0) & ((W != 2) | seen1)).all(axis=1)

def avoids_red(red):
    n, _, m = red.shape
    L = np.ones((n,m), np.uint8)
    R = L.copy()
    best = L[0].copy()
    for d in range(1,n):
        z = np.arange(n-d)
        edge = red[z,z+d]
        L, R = (np.maximum(L[:-1], 1 + edge * R[1:]),
                np.maximum(R[1:], 1 + edge * L[:-1]))
        np.maximum(best, L[-1], out=best)
        np.maximum(best, R[0], out=best)
    return best < 10

def independent_check(red):
    from functools import lru_cache
    n = len(red)
    @lru_cache(None)
    def tails(i,j,t):
        if not red[i,j]:
            return 0
        if t == 2:
            return 1
        return sum(tails(j,h,t-1) for h in range(min(i,j)+1,max(i,j)))
    I = sum(tails(i,j,10) for i in range(n) for j in range(i+1,n))
    R = sum(tails(j,i,10) for i in range(n) for j in range(i+1,n))
    C = sum(not any(red[p,q] for p,q in zip(s,s[1:]+s[:1]))
            for s in combinations(range(n),5))
    return I,R,C

for key in ("999","899","989"):
    W0,K0 = data["w"+key],data["k"+key]
    valid = usable_ranks(W0)
    W,K = W0[valid],K0[valid]
    n = W.shape[1]
    # The last rank has size nine: its vertices are sinks and no other
    # vertex is a sink, since all sinks together form a red clique.
    assert key[-1] == "9"
    # If x sees core vertices on both sides in cyclic anchor order,
    # any blue neighbor preceding x must be a source (rank 0), and any
    # following x must be a sink. Otherwise there is a blue perimeter
    # a,u,v,x,w or a,u,x,v,w. A full middle clique rules this case out.
    modes = ["prefix","suffix"] + (["mixed"] if key[1]=="8" else [])
    masks = {mode: np.zeros(len(W),np.uint32) for mode in modes}
    checks = []
    for k in range(n+1):
        ids = np.flatnonzero(K == k)
        for block in range(0,len(ids),512):
            ii = ids[block:block+512]
            V = W[ii].T
            m = len(ii)
            core = np.arange(n)
            core_red = np.where(core[:,None,None] < core[None,:,None],
                                V[:,None,:] >= V[None,:,:],
                                V[:,None,:] <= V[None,:,:])
            # Core identifiers 0..n-1 in anchor order, n=anchor, n+1=x.
            raw = np.zeros((n+2,n+2,m),np.uint8)
            raw[:n,:n] = core_red
            raw[n,n+1] = raw[n+1,n] = 1
            base = [*range(k,n),n,*range(k)]
            for h in range(n+2):
                order = base[:h]+[n+1]+base[h:]
                t = k+h if h <= n-k else h-(n-k+1)
                before = core[:,None] < t
                for mode in modes:
                    if mode == "prefix":
                        blue = before
                    elif mode == "suffix":
                        blue = ~before
                    else:
                        blue = (before & (V==0)) | (~before & (V==2))
                        if not blue[:t].any() or not blue[t:].any():
                            continue
                    raw[:n,n+1] = raw[n+1,:n] = ~blue
                    red = raw[np.ix_(order,order)]
                    ok = avoids_red(red)
                    if mode == "mixed":
                        ok &= blue[:t].any(axis=0) & blue[t:].any(axis=0)
                    masks[mode][ii] |= ok.astype(np.uint32) << h
                    if block == 0 and k == n//2 and h in (1,n//2,n) and len(checks)<9:
                        I,R,C = independent_check(red[:,:,0])
                        actual_mixed = mode!="mixed" or (blue[:t,0].any() and blue[t:,0].any())
                        assert C == 0 and bool(ok[0]) == ((I+R==0) and actual_mixed)
                        checks.append((h,mode,I,R,C))
    # These are exact single-outsider tests, not just forced-red filters.
    # In a one-sided completion, four core vertices between x's two blue
    # perimeter neighbors would have to increase through four ranks. In a
    # mixed completion, a sink on the suffix cannot move forward there and
    # a source on the prefix cannot be entered from earlier in that prefix.
    union = np.bitwise_or.reduce(list(masks.values()))
    freq = Counter(int(v).bit_count() for v in union)
    print("ranks",key,"input",len(W0),"rank-unattainable",int((~valid).sum()),
          "exact single-outsider word/cut/linear-gap counts",
          {s:sum(int(v).bit_count() for v in mask) for s,mask in masks.items()},
          "union",sum(k*v for k,v in freq.items()),flush=True)
    print("words/cuts by number of feasible gaps:",sorted(freq.items()),
          "direct (gap,mode,I,R,C) checks:",checks,flush=True)
    least = min(freq)
    idx = next(i for i,v in enumerate(union) if int(v).bit_count()==least)
    print("most constrained example","".join(map(str,W[idx])),int(K[idx]),
          {s:[h for h in range(n+2) if int(mask[idx])>>h&1] for s,mask in masks.items()},
          "elapsed",round(monotonic()-start,1),flush=True)
    out["ids"+key] = np.flatnonzero(valid)
    for mode,mask in masks.items():
        out[mode+key] = mask
with tempfile.NamedTemporaryFile(dir=".",prefix="anchor-outsider-gaps-",suffix=".npz",delete=False) as f:
    np.savez_compressed(f,**out)
    print("Saved exact gap masks:",f.name)
```
