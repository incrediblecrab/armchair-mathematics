```python
from math import comb
from time import monotonic
from collections import Counter
import numpy as np

start = monotonic()
def S(d,k):
    return sum(comb(d,j) for j in range(k+1))
types = [(a,j-a) for j in range(5) for a in range(j+1)]
word = np.arange(2048,dtype=np.int16)
pc = np.array([v.bit_count() for v in range(2048)],dtype=np.int8)
height = np.zeros((2048,2048),dtype=np.int8)
for h in range(1,12):
    f = pc[word & ((1<<h)-1)]
    np.maximum(height,f[:,None]+f[None,:]-h,out=height)
prof = [(a,u,b,t) for t,(a,b) in enumerate(types) for u in range(2048)
        if height[u,u]>=max(2*a,2*(int(pc[u])+b)-11)]
aa,uu,bb,tt = np.array(prof,dtype=np.int16).T
right = pc[uu]+bb
def conflicts(v,idx):
    return height[uu[v],uu[idx]] < np.maximum(aa[v]+aa[idx],right[v]+right[idx]-11)
groups = {}
allidx = np.arange(len(prof))
for v in range(len(prof)):
    groups.setdefault(np.packbits(conflicts(v,allidx)).tobytes(),[]).append(v)
members = list(groups.values())
rep = np.array([g[0] for g in members])
Q = len(rep)
E = np.array([conflicts(v,rep) for v in rep])
assert np.array_equal(E,E.T) and not E.diagonal().any()
deg = E.sum(axis=1)
mult = np.array([np.bincount(tt[g],minlength=15) for g in members],dtype=np.int64)
def splitvals(p,q):
    return [2*S(p+2*i,i)*S(q+2*(5-i),5-i) for i in range(6)]
def weights(p,q):
    return np.array([comb(p,a)*comb(q,b) for a,b in types],dtype=np.int64)

# The last unresolved pair in run 3 was (5,25), in order of increasing q.
one = lambda t: 2048 if not t else 2*S(10,(10-t)//2)
caps = np.array([min([2048,1124,464,134,24][a+b],one(2*a)*one(2*b)//2048)
                 for a,b in types])
pairs = [(p,q) for q in range(2,26) for p in range(2,q+1)
         if caps@weights(p,q)>max(splitvals(p,q))]
P = np.array([max(splitvals(p,q)) for p,q in pairs])
raw = np.array([weights(p,q) for p,q in pairs]).T.copy()
W = mult@raw
def edges(order):
    idx = np.array(order)
    mat = np.packbits(E[np.ix_(idx,idx)],axis=1,bitorder="little")
    return [int.from_bytes(row.tobytes(),"little") for row in mat]
def oldorder(w,mode):
    if mode==0:
        return sorted(range(Q),key=lambda v:(-int(w[v]),int(deg[v]),v))
    return sorted(range(Q),key=lambda v:(int(deg[v])/max(int(w[v]),1),v))
orders = [sorted(range(Q),key=lambda v:int(deg[v])),
          sorted(range(Q),key=lambda v:int(deg[v]),reverse=True)]
for p,q in [(2,2),(4,8),(10,10),(10,25),(3,20),(25,40)]:
    w = mult@weights(p,q)
    orders.extend(oldorder(w,mode) for mode in range(2))
best = W.sum(axis=0)
for order in orders:
    adj = edges(order)
    avail = (1<<Q)-1
    ub = np.zeros(len(pairs),dtype=np.int64)
    while avail:
        cand,cl = avail,[]
        while cand:
            bit = cand & -cand
            v = bit.bit_length()-1
            cl.append(order[v])
            avail ^= bit
            cand &= adj[v] & avail
        ub += W[cl].max(axis=0)
    np.minimum(best,ub,out=best)
active = np.flatnonzero(best>P).tolist()
assert len(active)==83

def cover(order,w):
    adj = edges(order)
    res = [int(w[v]) for v in order]
    avail = (1<<len(order))-1
    cost = 0
    while avail:
        cand,cl = avail,[]
        while cand:
            bit = cand & -cand
            j = bit.bit_length()-1
            cl.append(j)
            cand &= adj[j]
        d = min(res[j] for j in cl)
        assert d>0
        cost += d
        for j in cl:
            res[j] -= d
            if res[j]==0:
                avail ^= 1<<j
    return cost

# Several notions of scarcity: unweighted degree, induced degree, and
# conflict-neighbor weight, each relative to the demand for the vertex.
Em = E @ mult
records = {}
cache = {}
for j in active:
    w = W[:,j]
    idx = np.flatnonzero(w)
    maskkey = (min(pairs[j][0],4),min(pairs[j][1],4))
    if maskkey not in cache:
        cache[maskkey] = E[:,idx].sum(axis=1)
    induced = cache[maskkey][idx]
    mass = (Em@raw[:,j])[idx]
    wi = w[idx].astype(float)
    ranks = [(deg[idx]+1)/wi,(induced+1)/wi,(mass+1)/wi,
             (mass+1)/wi**1.5,(induced+1)/wi**0.75,
             (mass+1)**0.5*(induced+1)**0.5/wi,
             (induced+1)/wi**1.25]
    records[j] = [idx,wi,ranks,None]
    for k,score in enumerate(ranks):
        ub = cover(idx[np.argsort(score,kind="stable")],w)
        if ub<best[j]:
            best[j]=ub
            records[j][3]=("base",k)
        if best[j]<=P[j]:
            break
print("after base:",[(pairs[j],int(best[j]-P[j])) for j in active if best[j]>P[j]],
      "seconds",round(monotonic()-start,2),flush=True)

# Randomization affects *only* the vertex priority, never the bound.
# Favour/disfavour vertices of a known compatible split as a secondary bias.
splitmembers = []
for i in range(6):
    inside = ((aa+i <= pc[uu&((1<<(2*i))-1)]) &
              (bb+pc[uu>>(2*i+1)] <= 5-i))
    splitmembers.append(np.array([inside[g].any() for g in members]))
cnt = Counter()
for seed in range(300):
    alive = [j for j in active if best[j]>P[j]]
    if not alive or monotonic()-start>235:
        break
    for j in alive:
        idx,wi,ranks,_ = records[j]
        rng = np.random.default_rng(815321+4099*seed+j)
        k = int(rng.integers(len(ranks)))
        split = np.flatnonzero(np.array(splitvals(*pairs[j]))==P[j])
        i = int(rng.choice(split))
        amp = rng.choice([.005,.025,.08,.2,.4])
        bias = rng.choice([-.5,-.15,0.,0.,.15,.5])
        score = np.log(ranks[k]) + amp*rng.uniform(-1,1,len(idx)) + bias*splitmembers[i][idx]
        ub = cover(idx[np.argsort(score,kind="stable")],W[:,j])
        cnt[j]+=1
        if ub<best[j]:
            best[j]=ub
            records[j][3]=("random",seed)
    if seed in (0,4,19,49,99):
        print("round",seed,"unclosed",[(pairs[j],int(best[j]-P[j])) for j in alive if best[j]>P[j]],
              "seconds",round(monotonic()-start,2),flush=True)
print("remaining (p,q,P,upper,best priority,random tries):",
      [(*pairs[j],int(P[j]),int(best[j]),records[j][3],cnt[j]) for j in active if best[j]>P[j]])
print("small cases (p,q,P,best,priority):",
      [(*pairs[j],int(P[j]),int(best[j]),records[j][3]) for j in active if pairs[j][1]<=6])
print("closed by multicover:",sum(best[j]<=P[j] for j in active),"of",len(active),
      "; elapsed",round(monotonic()-start,2))
```
