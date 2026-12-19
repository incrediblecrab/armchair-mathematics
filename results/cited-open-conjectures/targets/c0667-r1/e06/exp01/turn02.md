```python
import os
for var in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[var] = "1"
import networkx as nx
import numpy as np
from collections import Counter, defaultdict
from math import sqrt

B = 1 << 50
C = 1 << 80
cases = {
    15: ([(7,5),(7,6),(7,7),(8,4),(8,5),(8,6)],
         1062957342718407273,1062957342718407275),
    16: ([(7,8),(8,5),(8,6),(8,7),(9,6)],
         212591468537475750,212591468537475752),
}

def orient(adj, root):
    order, parent, dist = [root], {root:-1}, {root:0}
    for v in order:
        for u in adj[v]:
            if u not in parent:
                parent[u] = v
                dist[u] = dist[v]+1
                order.append(u)
    idx = {v:i for i,v in enumerate(order)}
    return [-1]+[idx[parent[v]] for v in order[1:]], dist

def signature(par):
    ch = [[] for _ in par]
    for i in range(len(par)-1,0,-1):
        ch[par[i]].append(tuple(sorted(ch[i])))
    return tuple(sorted(ch[0]))

# Return (full determinant, root-deleted determinant) of XI-B*A.
# None means that a proper descendant pivot was nonpositive.
def determinants(par,X,last_weight=1):
    f = [X]*len(par)
    g = [1]*len(par)
    for i in range(len(par)-1,0,-1):
        if f[i] <= 0:
            return None
        j = par[i]
        w = last_weight if i==len(par)-1 else 1
        f[j] = f[j]*f[i] - (B*B)*w*g[j]*g[i]
        g[j] *= f[i]
    return f[0],g[0]

def isolate(par,guess,w=1):
    def above(x):
        z = determinants(par,x,w)
        return z is not None and z[0]>0
    x = int(guess*B)
    step = 1
    while above(x-step) or not above(x+step):
        step *= 2
    l,u = x-step,x+step
    while u-l>1:
        m = (l+u)//2
        if above(m): u=m
        else: l=m
    return l,u

for h,(buckets,Glo,Ghi) in cases.items():
    bset = set(buckets)
    comets = set()
    for k in range(h):
        d = h-1-k
        a = [[] for _ in range(h)]
        for i,j in ([(i,i+1) for i in range(d)]+[(0,i) for i in range(d+1,h)]):
            a[i].append(j); a[j].append(i)
        comets.add(signature(orient(a,d)[0]))
    counts, ties = Counter(), Counter()
    seen_unrooted = unique_losses = 0
    best = None
    for H in nx.nonisomorphic_trees(h):
        seen_unrooted += 1
        adj = [list(H[i]) for i in range(h)]
        # For d>0, deg(p)=h-d-s. A leaf cannot maximize since r>1.
        pp = [p for p in range(h) if len(adj[p])>=2 and
              any(h-d-s==len(adj[p]) for d,s in buckets)]
        if not pp: continue
        A = np.zeros((h,h))
        for i,j in H.edges: A[i,j]=A[j,i]=1
        eig,vec = np.linalg.eigh(A)
        ref = int(np.argmax(abs(vec[:,-1])))
        parref = orient(adj,ref)[0]
        rl,ru = isolate(parref,eig[-1])
        z = determinants(parref,rl)
        ref_lower = z[1] if z is not None else 0
        hits = defaultdict(set)
        for p in pp:
            if rl > len(adj[p])*B: continue
            par,dist = orient(adj,p)
            # At r, cofactors are proportional to squared Perron entries.
            # The cofactor at ru bounds that at r from above. At rl the
            # reference lower bound is used only if its forest is positive definite.
            if determinants(par,ru)[1] < ref_lower: continue
            for a,d in dist.items():
                key = (d,h-d-len(adj[p]))
                if key in bset: hits[a].add(key)
        rootings = {}
        for a,keys in hits.items():
            par = orient(adj,a)[0]
            sig = signature(par)
            if sig not in rootings: rootings[sig] = (a,par,set())
            rootings[sig][2].update(keys)
        for sig,(a,par,keys) in rootings.items():
            if sig in comets:
                ties.update(keys)
                continue
            # Symmetric sector: add a leaf at a with edge weight sqrt(2).
            # Antisymmetry and center deletion give lambda_2=r exactly.
            M = np.zeros((h+1,h+1))
            M[:h,:h] = A
            M[a,h]=M[h,a]=sqrt(2)
            tl,tu = isolate(par+[0],np.linalg.eigvalsh(M)[-1],2)
            gl,gu = tl-ru,tu-rl
            if gl*C <= Ghi*B:
                raise RuntimeError(("not a certified loss",h,par,keys,gl,gu))
            unique_losses += 1
            counts.update(keys)
            if best is None or gl<best[0]:
                best = (gl,gu,par,sorted(keys),rl,ru,tl,tu)
    print("h, unrooted trees, distinct non-comet survivor rootings:",
          h,seen_unrooted,unique_losses)
    print("two-edge buckets (d,s), certified losses, already-comet rootings:",
          [(key,counts[key],ties[key]) for key in buckets])
    if best:
        gl,gu,par,keys,rl,ru,tl,tu = best
        print("smallest gap lower endpoint: root=0, parents=",par,"buckets=",keys)
        print("2^50 intervals limb, doubled, gap:",(rl,ru),(tl,tu),(gl,gu))
        print("ratio times 10^6 enclosed by integers:",
              (10**6*gl*C//(B*Ghi),-(-10**6*gu*C//(B*Glo))))
```
