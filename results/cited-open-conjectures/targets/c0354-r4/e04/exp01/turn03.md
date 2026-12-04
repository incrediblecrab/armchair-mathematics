```python
from itertools import product
from math import comb, prod
from collections import Counter
from time import monotonic
import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import maximum_flow, breadth_first_order

start = monotonic()
b = np.array([6,7,13,13], dtype=np.int16)
M = 26109247360
lo = np.array(list(product(*(range(int(h)//2+1) for h in b))), dtype=np.int16)
sg = np.array(list(product((0,1), repeat=4)), dtype=bool)
V = np.where(sg[None,:,:], b-lo[:,None,:], lo[:,None,:])
distinct = ~((2*lo[:,None,:]==b) & sg[None,:,:]).any(2)
wt = np.array([prod(comb(int(h),int(k)) for h,k in zip(b,u)) for u in lo], dtype=np.int64)
def pos(x):
    return np.maximum(x,0).sum(axis=-1,dtype=np.int16)
def pack(x):
    y = np.packbits(x,axis=-1,bitorder="little")
    return y[...,0].astype(np.uint16) | (y[...,1].astype(np.uint16)<<8)
def good(z):
    return (pos(z)>=3) & (pos(-z)>=6)
ok = distinct & good(2*V-b)
root = pack(ok)
oi, si = np.nonzero(ok)
T, W = V[oi,si], wt[oi]
bits = (1<<si).astype(np.uint16)
P = [((T[:,0]+T[:,1]>=8)&(T[:,2]+T[:,3]<=10))]
for j in (2,3):
    P.append((T[:,j]>=8)&(T.sum(1)-T[:,j]<=10))
assert all(int(W[p].sum())==M for p in P)

adj = pack(good(V[:,:,None,:]+V[:,None,:,:]-b))
graphs, ids = np.unique(adj,axis=0,return_inverse=True)
ids=ids.ravel()
dp = np.zeros((len(graphs),65536),dtype=np.uint8)
for j in range(16):
    x=np.arange(1<<j,dtype=np.uint16)
    dp[:,1<<j:2<<j]=np.maximum(dp[:,:1<<j],1+dp[np.arange(len(graphs))[:,None],x & graphs[:,j,None]])
def ub(states):
    return dp[ids,states] @ wt

# C[i] is the complete allowed mask when type i is present.
C = np.empty((len(T),len(lo)),dtype=np.uint16)
for j in range(0,len(T),12):
    C[j:j+12]=pack(good(T[j:j+12,None,None,:]+V[None,:,:,:]-b)) & root
def active(state):
    return np.flatnonzero(state[oi]&bits)
def peel(state, verbose=False):
    while True:
        a=active(state)
        if int(ub(state))<=M: return None
        keep=a[ub(C[a]&state)>M]
        if verbose:
            print("root peeling: live before, live after, bound before:",
                  len(a),len(keep),int(ub(state)),flush=True)
        if len(keep)==len(a): return state
        state=np.zeros_like(root)
        np.bitwise_or.at(state,oi[keep],bits[keep])

root=peel(root,True)
rng=np.random.default_rng(39)
stats=Counter()
def certify(v):
    mi=mz=39
    for j,u in enumerate(T[v]):
        z=u+T[v[j:]]-b
        mi=min(mi,int(pos(z).min())); mz=min(mz,int(pos(-z).min()))
    return mi,mz,int(W[v].sum())

def closure(state):
    a=active(state)
    p=max(P,key=lambda h:int(W[a[h[a]]].sum()))
    ins,outs=a[p[a]],a[~p[a]]
    outside=int(W[outs].sum())
    if outside>M: return False
    if not len(outs): return True
    D=(C[outs[:,None],oi[ins]] & bits[ins])==0
    e,f=np.nonzero(D)
    n,m=len(outs),len(ins)
    s,t=n+m,n+m+1
    r=np.r_[np.full(n,s),e,n+np.arange(m)]
    c=np.r_[np.arange(n),n+f,np.full(m,t)]
    cap=np.r_[W[outs],W[outs[e]]+1,W[ins]]
    assert cap.max()<2**31
    G=csr_matrix((cap.astype(np.int32),(r,c)),shape=(t+1,t+1))
    flow=maximum_flow(G,s,t)
    bound=int(W[a].sum())-int(flow.flow_value)
    stats["flows"]+=1
    if bound<=M:
        stats["flow prunes"]+=1
        return True
    R=(G.astype(np.int64)-flow.flow).tocsr()
    R.eliminate_zeros()
    rr=breadth_first_order(R,s,directed=True,return_predecessors=False)
    add=rr[rr<n]
    v=np.r_[outs[add],ins[~D[add].any(axis=0)]]
    assert int(W[v].sum())==bound
    if all(np.all(C[i,oi[outs[add]]] & bits[outs[add]]) for i in outs[add]):
        cert=certify(v)
        assert cert[0]>=3 and cert[1]>=6 and cert[2]>M
        print("COUNTEREXAMPLE:",cert,"types:",T[v].tolist(),flush=True)
        raise SystemExit
    return False

if root is not None:
    grid=np.array(list(product(*(range(int(h)+1) for h in b))),dtype=np.int16)
    take=np.logical_and.reduce([(grid[:,i]%2==0)|(grid[:,i]==h) for i,h in enumerate(b)]) | (rng.random(len(grid))<.08)
    L=[]; R=[]
    for orient,t in ((1,3),(-1,6)):
        U=V if orient==1 else b-V
        for x in grid[take & (pos(2*grid-b)>=t)]:
            l=root & pack(~(U<=x).all(axis=2))
            r=root & pack(pos(U+x-b)>=t)
            if np.any(l!=root) and np.any(r!=root): L.append(l); R.append(r)
    L,R=np.array(L),np.array(R)
    def branch(state,depth):
        opts=np.arange(len(L)) if depth<2 else rng.choice(len(L),min(300,len(L)),replace=False)
        v,w=ub(L[opts]&state),ub(R[opts]&state)
        B=int(ub(state))
        choices=np.flatnonzero((v<B)&(w<B))
        if len(choices):
            j=choices[np.lexsort((v[choices]+w[choices],np.maximum(v[choices],w[choices])))[0]]
            return [(state&L[opts[j]],int(v[j])),(state&R[opts[j]],int(w[j]))]
        a=active(state)
        j=a[W[a].argmax()]
        l=state.copy(); l[oi[j]]^=bits[j]
        r=state&C[j]
        # If j conflicts with nothing, it cannot split the domain.
        if np.array_equal(r,state):
            for j in a:
                if np.any((state&C[j])!=state): break
            else:
                cert=certify(a)
                if cert[2]>M:
                    print("COUNTEREXAMPLE:",cert,"types:",T[a].tolist(),flush=True)
                    raise SystemExit
                return []
            l=state.copy(); l[oi[j]]^=bits[j]; r=state&C[j]
        return [(l,int(ub(l))),(r,int(ub(r)))]
    nodes=[(root,int(ub(root)))]
    for depth in range(1000):
        nxt=[]
        for k,(state,bound) in enumerate(nodes):
            if monotonic()-start>258:
                pending=nodes[k:]+nxt
                print("TIME FRONTIER: depth, unprocessed, max exact upper bound, stats:",
                      depth,len(pending),max(q for _,q in pending),dict(stats),flush=True)
                raise SystemExit
            if depth: state=peel(state)
            stats["visited"]+=1
            if state is None:
                stats["peel prunes"]+=1
                continue
            if closure(state): continue
            for child,q in branch(state,depth):
                if q>M: nxt.append((child,q))
                else: stats["pivot prunes"]+=1
        nodes=nxt
        print("depth complete, live, max bound, stats:",depth,len(nodes),
              max((q for _,q in nodes),default=M),dict(stats),flush=True)
        if not nodes: break
if root is None or not nodes:
    print("EXHAUSTED: exact block-type optimum",M,flush=True)
```
