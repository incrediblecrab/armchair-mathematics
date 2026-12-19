```python
from math import comb
from itertools import accumulate
from hashlib import sha256
import numpy as np

def S(m,r):
    return sum(comb(m,j) for j in range(r+1))
def splits(p,q):
    return [2*S(p+2*i,i)*S(q+8-2*i,4-i) for i in range(5)]

# Equation (1.1) followed by Theorem 1.1: on n-1=q+9 coordinates
# the q-intersecting extremum has one free bit and a core of size q+8.
for q in (1,2):
    exact = 2*S(q+8,4)
    assert exact == max(splits(1,q))
    print("p=1 theorem certificate: q, exact count, split counts",
          q, exact, splits(1,q))

U = np.array([[0,*accumulate((w>>h)&1 for h in range(9))]
              for w in range(512)], dtype=np.int16)
K = np.maximum.reduce([U[:,h,None]+U[None,:,h]-h for h in range(10)])
p = q = 2
P = max(splits(p,q))
V = [(a,w,d-a) for d in range(4) for a in range(d+1) for w in range(512)
     if a<=p and d-a<=q and K[w,w]>=max(2*a,2*(int(U[w,9])+d-a)-9)]
a,w,b = np.array(V).T
end = U[w,9]+b
bad = K[w[:,None],w] < np.maximum(a[:,None]+a,end[:,None]+end-9)
def bits(row):
    return int.from_bytes(np.packbits(row,bitorder="little").tobytes(),"little")
def ids(m):
    while m:
        z = m & -m
        yield z.bit_length()-1
        m ^= z
G = list(map(bits,bad))
ws = [comb(p,a)*comb(q,b) for a,w,b in V]
live = (1<<len(V))-1
bank = 0

# Only merge identical open neighborhoods, bank isolated vertices, and
# fold simplicial vertices. Independently check the clique for every fold.
while True:
    old = live
    groups = {}
    for v in ids(old):
        key = G[v] & old
        if key in groups:
            u = groups[key]
            assert not (G[v]>>u)&1
            ws[u] += ws[v]
            live ^= 1<<v
        else:
            groups[key] = v
    for v in list(ids(live)):
        if not (live>>v)&1: continue
        nb = G[v] & live
        if all((nb & ~(G[u]|(1<<u)))==0 for u in ids(nb)):
            bank += ws[v]
            live ^= 1<<v
            for u in ids(nb):
                ws[u] -= ws[v]
                if ws[u]<=0: live ^= 1<<u
    if live==old: break
V0 = list(ids(live))
n0 = len(V0)
D = bad[np.ix_(V0,V0)]
weights = [ws[v] for v in V0]
deg = D.sum(axis=1).tolist()
full = (1<<n0)-1
print("(2,2), no boundary: P, bank, residual vertices:",P,bank,n0,flush=True)

# Fixed, portable order generator. A leaf certificate names the order:
# repeatedly greedily form a conflict clique, subtract its minimum remaining
# demand, remove zeros, and restart. Replay checks every pair and every demand.
def mix(x):
    x = (x^(x>>16))*0x7feb352d & 0xffffffff
    x = (x^(x>>15))*0x846ca68b & 0xffffffff
    return x^(x>>16)
orders = {}
def getorder(seed):
    if seed not in orders:
        def key(v):
            noise = mix(v+0x9e3779b9*seed) % (1,8,24,64,160,320)[seed%6]
            d = deg[v]+noise
            mode = (seed//6)%4
            if mode==0: return (d,-weights[v],v)
            if mode==1: return (d,weights[v],v)
            if mode==2: return (-weights[v],d,v)
            return (1024*d//weights[v],d,v)
        ix = sorted(range(n0),key=key)
        orders[seed] = (ix,[bits(r) for r in D[np.ix_(ix,ix)]])
    return orders[seed]
def cover(mask,seed,verify=False):
    ix,adj = getorder(seed)
    r = [weights[v] if (mask>>v)&1 else 0 for v in ix]
    orig = r.copy() if verify else None
    used = [0]*len(ix) if verify else None
    left = sum(1<<j for j,x in enumerate(r) if x)
    cost = 0
    while left:
        cand,cl = left,[]
        while cand:
            v = (cand&-cand).bit_length()-1
            cl.append(v)
            cand &= adj[v]
        t = min(r[v] for v in cl)
        if verify:
            assert all(D[ix[u],ix[v]] for j,u in enumerate(cl) for v in cl[j+1:])
            for v in cl: used[v] += t
        for v in cl:
            r[v] -= t
            if not r[v]: left ^= 1<<v
        cost += t
    if verify: assert used==orig
    return cost

GG = list(map(bits,D))
def member(v):
    a,w,b = V[V0[v]]
    return U[w,4]>=a+2 and int(U[w,9]-U[w,5])+b<=2
tree = []
best_root = [10**9,None]
def prove(mask,target,depth,path):
    seeds = range(128 if not path else 24)
    for seed in seeds:
        c = cover(mask,seed)
        if not path and c<best_root[0]: best_root[:] = [c,seed]
        if c<=target:
            assert cover(mask,seed,True)==c
            tree.append((path,"leaf",seed,c,target))
            return True
    if depth==0 or not mask: return False
    v = max(ids(mask),key=lambda j:(member(j),min(weights[j],8)*
                                    (GG[j]&mask).bit_count(),-j))
    rest = mask^(1<<v)
    mark = len(tree)
    tree.append((path,"branch",V[V0[v]],weights[v]))
    if (prove(rest,target,depth-1,path+"0") and
        prove(rest&~GG[v],target-weights[v],depth-1,path+"1")):
        return True
    del tree[mark:]
    return False

done = prove(full,P-bank,6,"")
print("split counts:",splits(2,2),"best root cover including bank:",
      best_root[0]+bank,"order",best_root[1])
print("certified:",done,"tree size:",len(tree),"certificate:",tree[:100])
if done:
    print("certificate SHA256:",sha256(repr(tree).encode()).hexdigest())
```
