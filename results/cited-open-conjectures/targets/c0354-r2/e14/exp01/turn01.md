```python
from math import comb
from pathlib import Path
from tempfile import mkdtemp
import numpy as np

s = 9
A = [[sum(comb(t + 2*i, j) for j in range(i+1)) for i in range(5)]
     for t in range(768)]
groups = [(x, k-x) for k in range(1, 4) for x in range(k+1)]
pairs, Ms, Bs = [], [], []
tested = 0
for h in range(4, 768):
    B = 512 + 260*h + 92*comb(h, 2) + 20*comb(h, 3)
    for p in range(2, h//2 + 1):
        q = h-p
        tested += 1
        M = 2*max(A[p][i]*A[q][4-i] for i in range(5))
        if B > M:
            pairs.append((p, q))
            Ms.append(M)
            Bs.append(B)
W = np.array([[comb(p,x)*comb(q,y) for x,y in groups] for p,q in pairs],
             dtype=np.int64)
M = np.array(Ms, dtype=np.int64)
print("parameter pairs:", tested, "closed by B:", tested-len(M),
      "requiring graph:", len(M), "largest surviving h:", max(p+q for p,q in pairs),
      flush=True)

T = np.arange(512)
r = np.array([t.bit_count() for t in range(512)], dtype=np.int16)
pref = np.array([[(t & ((1<<d)-1)).bit_count() for t in range(512)]
                 for d in range(10)], dtype=np.int16)
H = np.maximum.reduce([pref[d,:,None] + pref[d,None,:] - d for d in range(10)])
K = H + 9 - r[:,None] - r[None,:]
assert np.all((H >= 0) & (K >= 0))
types = [(g,t) for g,(x,y) in enumerate(groups) for t in range(512)
         if H[t,t] >= 2*x and K[t,t] >= 2*y]

def graph(types):
    g,t = np.array(types).T
    x,y = np.array(groups)[g].T
    a = ((H[np.ix_(t,t)] >= x[:,None]+x) &
         (K[np.ix_(t,t)] >= y[:,None]+y))
    z = ((H[t,:] >= x[:,None]) & (K[t,:] >= y[:,None]))
    return g,t,a,z

g,t,adj,zadj = graph(types)
within_degree = (adj & (g[:,None] == g)).sum(axis=1)
types = [types[i] for i in sorted(range(len(types)),
                                  key=lambda i:(int(g[i]),-int(within_degree[i]),int(t[i])))]
g,t,adj,zadj = graph(types)
N = len(types)
assert N == 876 and np.all(adj.diagonal()) and np.array_equal(adj,adj.T)
G = len(groups)
ng = np.bincount(g, minlength=G)
assert np.array_equal(512 + W @ ng, Bs)
np.fill_diagonal(adj, False)

def bits(a):
    return int.from_bytes(np.packbits(a,bitorder="little").tobytes(),"little")

nb = [bits(row) for row in adj]
zb = [bits(row) for row in zadj]
gm = [bits(g == j) for j in range(G)]
order = sorted(range(N),key=lambda i:(-sum(groups[g[i]]),zb[i].bit_count(),
                                       nb[i].bit_count(),i))

# Deterministic independent classes of the compatibility graph. A clique
# meets each class at most once. Within a group every weight is identical.
def colors(c, high):
    k = 0
    while c:
        avail = c
        while avail:
            b = 1 << (avail.bit_length()-1) if high else avail & -avail
            i = b.bit_length()-1
            c ^= b
            avail &= ~(b | nb[i])
        k += 1
    return k

def caps(c):
    return [min(colors(c & m,False), colors(c & m,True)) for m in gm]

full = (1<<N)-1
rootcaps = caps(full)
rootub = 512 + W @ rootcaps
print("positive types per (x,y):", list(zip(groups,ng.tolist())),
      "root color counts:", rootcaps, "root survivors:", int((rootub>M).sum()),
      flush=True)

# Partition by the FIRST selected positive type; the empty selection has size 512.
# Each row is a replayable certificate: first type, zero count and color counts.
rows, zeros = [], []
later = full
for v in order:
    later ^= 1<<v
    row = caps(nb[v] & later)
    row[g[v]] += 1
    rows.append(row)
    zeros.append(zb[v].bit_count())
assert later == 0 and M.min() >= 512
rows = np.array(rows,dtype=np.int64)
zeros = np.array(zeros,dtype=np.int64)
worst = np.full(len(M),512,dtype=np.int64)
opens = np.zeros(len(M),dtype=np.int64)
for start in range(0,N,64):
    stop = min(start+64,N)
    ub = W @ rows[start:stop].T + zeros[start:stop]
    feasible = W[:,g[order[start:stop]]] > 0
    ub = np.where(feasible,ub,0)
    worst = np.maximum(worst,ub.max(axis=1))
    opens += (ub > M[:,None]).sum(axis=1)
worst = np.minimum(worst,rootub)
opens[rootub <= M] = 0
left = np.flatnonzero(opens)
print("closed by graph through depth 1:", len(M)-len(left),
      "unfinished pairs:", len(left), "unfinished (pair,branch) count:", int(opens.sum()))
if len(left):
    print("unfinished ranges: p", (min(pairs[i][0] for i in left),max(pairs[i][0] for i in left)),
          "q", (min(pairs[i][1] for i in left),max(pairs[i][1] for i in left)))
    print("first unfinished (p,q,M,upper,branches):",
          [(*pairs[i],int(M[i]),int(worst[i]),int(opens[i])) for i in left[:20]])
out = Path(mkdtemp(prefix="slack9-proof-",dir=".")).resolve() / "depth1.npz"
np.savez_compressed(out,groups=groups,types=types,order=order,
                    adj=np.packbits(adj,axis=1,bitorder="little"),
                    zadj=np.packbits(zadj,axis=1,bitorder="little"),
                    pairs=pairs,M=M,B=Bs,W=W,rootcaps=rootcaps,rows=rows,
                    zeros=zeros,upper=worst,opens=opens)
print("replay archive:", out, flush=True)
```
