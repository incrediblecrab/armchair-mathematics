```python
from itertools import product
from math import comb, prod
import numpy as np

b = np.array([6,7,13,13], dtype=np.int16)
M = 26109247360
# Each row is an orbit under independent reflections of the four counts.
lo = np.array(list(product(*(range(int(h)//2+1) for h in b))), dtype=np.int16)
sign = np.array(list(product((0,1), repeat=4)), dtype=bool)
V = np.where(sign[None,:,:], b-lo[:,None,:], lo[:,None,:])
distinct = ~((lo[:,None,:]*2 == b) & sign[None,:,:]).any(2)
wt = np.array([prod(comb(int(h),int(k)) for h,k in zip(b,u)) for u in lo], dtype=np.int64)
def pos(z):
    return np.maximum(z,0).sum(axis=-1, dtype=np.int16)
def pack(x):
    y = np.packbits(x, axis=-1, bitorder="little")
    return y[...,0].astype(np.uint16) | (y[...,1].astype(np.uint16)<<8)
z = 2*V-b
root = pack(distinct & (pos(z)>=3) & (pos(-z)>=6))
P = pack(distinct & (V[:,:,0]+V[:,:,1]>=8) & (V[:,:,2]+V[:,:,3]<=10))
pc = np.array([i.bit_count() for i in range(65536)], dtype=np.uint8)
assert int(wt@pc[P]) == M and int(pc[root].sum())==6541

# Exact independent-number lookup for every induced subgraph of a sign orbit.
z = V[:,:,None,:]+V[:,None,:,:]-b
adj = pack((pos(z)>=3) & (pos(-z)>=6))
graphs, ids = np.unique(adj,axis=0,return_inverse=True)
dp = np.zeros((len(graphs),65536),dtype=np.uint8)
g = np.arange(len(graphs))[:,None]
for j in range(16):
    x = np.arange(1<<j,dtype=np.uint16)
    dp[:,1<<j:2<<j] = np.maximum(dp[:,:1<<j],1+dp[g,x & graphs[:,j,None]])
def ub(states):
    return dp[ids,states] @ wt
print("sign orbits, distinct graphs, raw weight, sign-orbit upper bound, benchmark:",
      len(lo),len(graphs),int(pc[root]@wt),int(ub(root)),M,flush=True)

# For an intersection pivot x, either F has no type <=x, or it has
# no type conflicting with x on common ones. Reverse for common zeros.
# Both branches are necessary alternatives, even if x itself is not in F.
T = np.array(list(product(*(range(int(h)+1) for h in b))), dtype=np.int16)
grids = [np.isin(T[:,i],list(range(0,int(h)+1,2))+[int(h)]) for i,h in enumerate(b)]
grid = np.logical_and.reduce(grids)
rng=np.random.default_rng(39)
sample = grid | (rng.random(len(T)) < .12)
L=[]; R=[]; labels=[]
for orient, t in [(1,3),(-1,6)]:
    U = V if orient==1 else b-V
    piv = T[sample & (pos(2*T-b)>=t)]
    for x in piv:
        l=pack(~(U<=x).all(axis=2)) & root
        r=pack(pos(U+x-b)>=t) & root
        if np.any(l!=root) and np.any(r!=root):
            L.append(l); R.append(r); labels.append((orient,tuple(map(int,x))))
L=np.array(L); R=np.array(R)
print("branch pivots:",len(L),flush=True)

def choose(state, options):
    a=ub(L[options]&state); d=ub(R[options]&state)
    k=np.lexsort((a+d,np.maximum(a,d)))[0]
    return int(options[k]),int(a[k]),int(d[k])
allopts=np.arange(len(L))
# Strong branching near the root, with an exact upper bound throughout.
nodes=[root]; pruned=0
for depth in range(7):
    nxt=[]
    for state in nodes:
        opts=allopts if depth<=1 else rng.choice(allopts,min(350,len(L)),replace=False)
        j,v,w=choose(state,opts)
        if depth==0:
            print("root pivot (+ for ones, - for zeros; counts in that orientation), child bounds:",
                  labels[j],v,w,flush=True)
        for mask,bound in [(L[j],v),(R[j],w)]:
            if bound<=M:
                pruned+=1
            else:
                nxt.append(state&mask)
    nodes=nxt
    if not nodes:
        print("all branches excluded at depth",depth+1,flush=True)
        break
    bounds=sorted(int(ub(x)) for x in nodes)
    print("depth, live, cumulative prunes, min/median/max live cardinality bound:",
          depth+1,len(nodes),pruned,bounds[0],bounds[len(nodes)//2],bounds[-1],flush=True)
```
