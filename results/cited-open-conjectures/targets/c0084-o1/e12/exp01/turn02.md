```python
from pathlib import Path
import sys, pickle
work = Path("/tmp/lookup34_uvow2hd9")
sys.path.insert(0, str(work))
import engine as e

src = r'''
from array import array
from collections import Counter
from time import monotonic
import gc
import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import breadth_first_order
import engine as e

def live_nfa(k):
    t = monotonic()
    tails = [e.E]
    tailids = {e.E:0}
    cones = {u:i for i,u in enumerate(e.C)}
    def tail(g):
        v = tailids.get(g)
        if v is None:
            v = tailids[g] = len(tails)
            assert v < 1<<20
            tails.append(g)
        return v
    def enc(st):
        W,Y,i,j,m,d,X,H = st
        v = cones[W] | cones[Y]<<4 | i<<8 | j<<11 | m<<14 | d<<15
        return v | tail(X)<<17 | tail(H)<<37
    def dec(v):
        return (e.C[v&15],e.C[v>>4&15],v>>8&7,v>>11&7,v>>14&1,
                v>>15&3,tails[v>>17&0xfffff],tails[v>>37])
    start = enc(e.initial())
    vs = array("Q",[start])
    ids = {start:0}
    offsets = array("i",[0])
    dst = array("i")
    lab = bytearray()
    acc = array("i")
    for p,v in enumerate(vs):
        st = dec(v)
        if e.accept(k,st):
            acc.append(p)
        for a,h in e.edges(k,st):
            _,_,i,j,m,d,X,H = h
            # No asynchronous steps remain, so right cancellation decides equality.
            if i == k and m and j+1+2*d == k and X != H:
                continue
            u = enc(h)
            q = ids.get(u)
            if q is None:
                q = ids[u] = len(vs)
                vs.append(u)
            lab.append(a)
            dst.append(q)
        offsets.append(len(dst))
    n = len(vs)
    print("raw",k,n,len(dst),"tails",len(tails),"finals",len(acc),
          "seconds",round(monotonic()-t,2),flush=True)
    del vs, ids, tailids
    gc.collect()
    # Append a synthetic source to the transposed graph for multi-final reachability.
    ori = csr_matrix((np.ones(len(dst),dtype=np.int8),np.frombuffer(dst,np.int32),
                     np.frombuffer(offsets,np.int32)),shape=(n,n))
    rev = ori.transpose().tocsr()
    del ori
    def back():
        J = np.concatenate((rev.indices,np.array(acc,dtype=np.int32)))
        I = np.append(rev.indptr,np.int32(len(J)))
        G = csr_matrix((np.ones(len(J),np.int8),J,I),shape=(n+1,n+1))
        return breadth_first_order(G,n,directed=True,return_predecessors=False)
    reach = np.sort(back())
    del rev
    assert reach[-1] == n and reach[0] == 0
    reach = reach[:-1]
    ix = np.full(n,-1,np.int32)
    ix[reach] = np.arange(len(reach),dtype=np.int32)
    qnew = ix[np.frombuffer(dst,np.int32)].tolist()
    rows = [tuple((lab[j],qnew[j]) for j in range(offsets[p],offsets[p+1]) if qnew[j]>=0)
            for p in reach.tolist()]
    final = {int(ix[p]) for p in acc}
    print("live",k,len(rows),sum(map(len,rows)),"seconds",round(monotonic()-t,2),flush=True)
    return rows, final

def quotient(rows,final):
    # Forward transitions agree as multisets for each label and destination block.
    col = [int(p in final) for p in range(len(rows))]
    sizes = [len(set(col))]
    while True:
        ids = {}
        new = [ids.setdefault((col[p],tuple(sorted((a,col[q]) for a,q in r))),len(ids))
               for p,r in enumerate(rows)]
        sizes.append(len(ids))
        if sizes[-1] == sizes[-2]:
            break
        col = new
    col = new
    out = [None]*sizes[-1]
    for p,r in enumerate(rows):
        if out[col[p]] is None:
            out[col[p]] = tuple(sorted((a,col[q]) for a,q in r))
    assert col[0] == 0
    print("weighted refinement",sizes,"quotient arcs",sum(map(len,out)),flush=True)
    return out, {col[p] for p in final}
'''
(work/"compact.py").write_text(src)
from compact import live_nfa, quotient
for k in (3,5):
    raw = pickle.loads((work/"nfa3.pkl").read_bytes()) if k==3 else live_nfa(k)
    red = quotient(*raw)
    (work/f"weighted{k}.pkl").write_bytes(pickle.dumps(red))
    if k==5:
        (work/"nfa5.pkl").write_bytes(pickle.dumps(raw))
    del raw,red

from itertools import combinations
from collections import Counter
rows,final = pickle.loads((work/"weighted5.pkl").read_bytes())
front = [e.E]
hist = Counter()
for L in range(1,9):
    front = [h for g in front for s in e.GEN for h,d,c in [e.mul(g,s)] if d==1 and c]
    if L < 5:
        continue
    for g in front:
        w = e.spell(g)
        up = e.direct(w)
        for D in combinations(range(L),5):
            x = e.nf(''.join(s for i,s in enumerate(w) if i not in D))
            if len(e.spell(x)) != L-5:
                continue
            n = e.count(rows,final,w,D)
            assert n == len(up[x]), (w,D,n,len(up[x]))
            hist[n-5] += 1
print("corank-five full-interval cross-check by defect:", sorted(hist.items()))
```
