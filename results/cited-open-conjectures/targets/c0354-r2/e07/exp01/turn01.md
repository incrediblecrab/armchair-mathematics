```python
from itertools import product
from math import comb, prod
from time import monotonic
import numpy as np

def benchmark(m,t):
    n = 2*m+1
    H = {a:sum(comb(a,j) for j in range((a+t)//2,a+1))
         for a in range(t,n-t+1,2)}
    return max((H[a]*H[b] << (n-a-b),a,b)
               for a in H for b in H if a+b<=n)

def instance(m,t,d):
    b = (d,m-d,d,m-d)
    V = np.array(list(product(*(range(k+1) for k in b))),dtype=np.int16)
    W = np.array([prod(comb(k,int(i)) for k,i in zip(b,u)) for u in V],
                 dtype=np.int64)
    # Compress by swapping entire corresponding blocks, separately for
    # each of the two pairs. A singleton orientation moves to high-left;
    # if both were present, retain both. Weights are unchanged.
    # Common ones and common zeros are smallest for opposite orientations
    # (rearrangement for x_+); directed differences against tau likewise.
    # Thus compression preserves feasibility. In a compressed solution a
    # high-right profile forces its high-left reflection, in each pair.
    H = np.maximum(V[:,:2],V[:,2:])
    L = np.minimum(V[:,:2],V[:,2:])
    R = V[:,:2] < V[:,2:]
    B = np.array(b[:2],dtype=np.int16)
    def compatible(h,l,r,H,L,R):
        opp = r|R
        a,c = np.where(opp,L,H),np.where(opp,H,L)
        p,q = h+a-B,l+c-B
        f,g = h-c,l-a
        pos = lambda x:np.maximum(x,0)
        return (((pos(p)+pos(q)).sum(-1)>=t)
                & ((pos(-p)+pos(-q)).sum(-1)>=t-1)
                & ((pos(f)+pos(g)).sum(-1)>=t)
                & ((pos(-f)+pos(-g)).sum(-1)>=t))
    ok = compatible(H,L,R,H,L,R)
    order = np.flatnonzero(ok)
    order = order[np.argsort(-W[order],kind="stable")]
    V,W,H,L,R = (a[order] for a in (V,W,H,L,R))
    def bits(a):
        return int.from_bytes(np.packbits(a,bitorder="little").tobytes(),"little")
    adj = []
    for i in range(0,len(V),32):
        rows = compatible(H[i:i+32,None],L[i:i+32,None],R[i:i+32,None],H,L,R)
        adj.extend(bits(row) ^ (1<<(i+j)) for j,row in enumerate(rows))
    return V,list(map(int,W)),adj

def decide(V,W,adj,target,seconds):
    deadline = monotonic()+seconds
    calls = 0
    full = (1<<len(W))-1
    def dfs(P,need,path):
        nonlocal calls
        calls += 1
        if calls%32==0 and monotonic()>deadline:
            raise TimeoutError
        if need<=0: return path
        if not P: return None
        # Exact weighted coloring bound. Each class consists of mutually
        # conflicting profiles. Stop before spending the last unit needed:
        # any feasible extension must contain an uncovered vertex.
        residual = W.copy()
        live = P
        while live:
            cand = live
            group = []
            while cand:
                bit = cand & -cand
                j = bit.bit_length()-1
                group.append(j)
                cand &= ~(adj[j]|bit)
            amt = min(residual[j] for j in group)
            if amt>=need: break
            need -= amt
            for j in group:
                residual[j] -= amt
                if residual[j]==0: live ^= 1<<j
        if not live: return None
        # Use the original threshold for recursive subproblems.
        required = target-sum(W[j] for j in path)
        while live:
            bit = live & -live
            j = bit.bit_length()-1
            ans = dfs(P&adj[j],required-W[j],path+[j])
            if ans is not None: return ans
            live ^= bit
            P ^= bit
        return None
    try:
        sol = dfs(full,target,[])
        return ("NO" if sol is None else "HIT",calls,sol)
    except TimeoutError:
        return ("OPEN",calls,None)

def checkhit(m,t,d,V,W,sol):
    U = [tuple(map(int,V[j])) for j in sol]
    b=(d,m-d,d,m-d)
    mins=[2*m]*4
    for u in U:
        for v in U:
            w=v[2:]+v[:2]
            s=[sum(max(x+y-k,0) for x,y,k in zip(u,v,b)),
               sum(max(k-x-y,0) for x,y,k in zip(u,v,b)),
               sum(max(x-y,0) for x,y in zip(u,w)),
               sum(max(y-x,0) for x,y in zip(u,w))]
            mins=list(map(min,mins,s))
    mass=2*sum(prod(comb(k,x) for k,x in zip(b,u)) for u in U)
    M=benchmark(m,t)[0]
    assert all(x>=y for x,y in zip(mins,(t,t-1,t,t))) and mass>M
    print("CERTIFICATE",m,t,d,b,U,mins,mass,M,flush=True)

m,t=14,2
M,a,b=benchmark(m,t)
print("global benchmark",M,"split",a,b,"slice target",M//2+1,flush=True)
for d in range(1,m//2+1):
    V,W,adj=instance(m,t,d)
    start=monotonic()
    status,calls,sol=decide(V,W,adj,M//2+1,12)
    print("d",d,"eligible after orientation compression",len(W),
          "total weight",sum(W),"decision",status,"nodes",calls,
          "seconds",round(monotonic()-start,2),flush=True)
    if sol is not None:
        checkhit(m,t,d,V,W,sol)
        break
```
