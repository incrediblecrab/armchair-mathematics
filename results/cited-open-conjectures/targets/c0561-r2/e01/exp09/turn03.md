```python
from functools import lru_cache
from math import comb
from time import monotonic
import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import maximum_flow, breadth_first_order

# Instead of fixing a singleton-promotion or reverse-compression cutoff,
# allow an ARBITRARY selection of pair-histogram/tail-rank profiles.
# This includes every such cutoff whose output has the stated symmetry.
def all_rules(m, s, d, seconds):
    n = 2*m+s
    target = comb(n,d)
    deadline = monotonic()+seconds
    H = [(m-l-r-f,l,r,f,t) for f in range(m+1) for l in range(m-f+1)
         for r in range(m-f-l+1) for t in range(s+1)]
    N = len(H)
    idx = {h:i for i,h in enumerate(H)}
    U = (1 << N)-1
    w = np.array([comb(m,e)*comb(m-e,l)*comb(m-e-l,r)*comb(s,t)
                  for e,l,r,f,t in H],dtype=np.int32)
    assert sum(map(int,w)) == 1 << n

    # Weighted Dilworth network. Left_i -> right_j for one-coordinate
    # extensions; right_i -> left_i lets a path continue to ANY strict
    # extension. Zeroing a profile weight forbids selecting that profile
    # but does not interrupt paths representing comparabilities.
    src,snk = 2*N,2*N+1
    edges = {}
    inf = (1 << n)+1
    for i,h in enumerate(H):
        edges[src,i] = edges[N+i,snk] = 1
        edges[N+i,i] = inf
        for x,y in ((0,1),(0,2),(1,3),(2,3)):
            if h[x]:
                g = list(h)
                g[x] -= 1
                g[y] += 1
                edges[i,N+idx[tuple(g)]] = inf
        if h[4]<s:
            edges[i,N+idx[h[:4]+(h[4]+1,)]] = inf
    row,col = zip(*edges)
    G = csr_matrix((list(edges.values()),(row,col)),
                   shape=(snk+1,snk+1),dtype=np.int32)
    def slot(i,j):
        a,b = G.indptr[i:i+2]
        return a+np.searchsorted(G.indices[a:b],j)
    Lslot = np.array([slot(src,i) for i in range(N)])
    Rslot = np.array([slot(N+i,snk) for i in range(N)])

    calls = nodes = 0
    @lru_cache(maxsize=40000)
    def optimum(allowed):
        nonlocal calls
        calls += 1
        if calls%32 == 1 and monotonic()>deadline:
            raise TimeoutError
        on = np.unpackbits(np.frombuffer(allowed.to_bytes((N+7)//8,'little'),
                                        dtype=np.uint8),bitorder='little')[:N]
        cap = on*w
        G.data[Lslot] = G.data[Rslot] = cap
        flow = maximum_flow(G,src,snk)
        width = int(cap.sum())-int(flow.flow_value)
        if width <= target:
            return width,0
        residual = G-flow.flow
        residual.eliminate_zeros()
        reach = np.zeros(snk+1,dtype=np.bool_)
        reach[breadth_first_order(residual,src,return_predecessors=False)] = 1
        chosen = on.astype(bool) & reach[:N] & ~reach[N:2*N]
        assert int(w[chosen].sum()) == width
        return width,int.from_bytes(np.packbits(chosen,bitorder='little').tobytes(),'little')

    @lru_cache(None)
    def ext(e,l,r,f,A,B,C,D,U0):
        if U0:
            return ext(e,l,r,f,A,B,C+1,D,U0-1)|ext(e,l,r,f,A,B,C,D+1,U0-1)
        if A:
            return ext(e+1,l,r,f,A-1,B,C,D,0)|ext(e,l,r+1,f,A-1,B,C,D,0)
        if B:
            return ext(e,l+1,r,f,0,B-1,C,D,0)|ext(e,l,r,f+1,0,B-1,C,D,0)
        if C:
            return ext(e+1,l,r,f,0,0,C-1,D,0)|ext(e,l+1,r,f,0,0,C-1,D,0)
        if D:
            return ext(e,l,r+1,f,0,0,0,D-1,0)|ext(e,l,r,f+1,0,0,0,D-1,0)
        return 1 << idx[e,l,r,f,0]

    probes = []
    K = d+1
    for k in range(min(s,K)+1):
        for b in range((K-k)//2+1):
            if K-k-b>m:
                continue
            for L in range(K-k-2*b+1):
                R = K-k-2*b-L
                refs = {}
                for e in range(b+1):
                    for l in range(b-e+1):
                        for r in range(b-e-l+1):
                            f = b-e-l-r
                            for x in range(L+1):
                                for y in range(R+1):
                                    v = (e,l,r,f,L-x,x,R-y,y,m-b-L-R)
                                    mask = ext(*v)
                                    for j in range(k+1):
                                        mask2 = sum(mask << t for t in range(j,j+s-k+1))
                                        refs[mask2] = (v,j)
                probes.append(((b,L,R,k),refs))
    ext.cache_clear()

    def minimal(ms):
        ans = []
        for v in sorted(set(ms),key=int.bit_count):
            if not any((v & a)==a for a in ans):
                ans.append(v)
        return ans

    @lru_cache(maxsize=16000)
    def search(allowed):
        nonlocal nodes
        nodes += 1
        size,F = optimum(allowed)
        if not F:
            return 0
        options = []
        for shape,refs in probes:
            if all(F & M for M in refs):
                cuts = minimal(allowed & M for M in refs)
                # If F shatters the probe, every admissible descendant
                # has to discard at least one of these completion masks.
                options.append((len(cuts),-min((M&F).bit_count() for M in cuts),cuts))
        if not options:
            return F
        best = None
        for _,__,cuts in sorted(options,key=lambda o:o[:2])[:5]:
            children = []
            for M in cuts:
                rem = allowed ^ M
                width,_ = optimum(rem)
                if width>target:
                    children.append((width,rem))
                    if best is not None and len(children)>=len(best):
                        break
            else:
                if not children:
                    return 0
                if best is None or len(children)<len(best):
                    best = children
                if len(best)==1:
                    break
        for _,child in sorted(best):
            sol = search(child)
            if sol:
                return sol
        return 0

    result = False
    try:
        sol = search(U)
        if not sol:
            # The complete d-layer attains target, so this is an exact optimum.
            print("EXACT MAX",m,s,d,target,"search nodes,flows",nodes,calls,flush=True)
        else:
            selected = [H[i] for i in range(N) if sol>>i&1]
            def le(a,b):
                return (a[0]>=b[0] and a[3]<=b[3] and a[1]+a[3]<=b[1]+b[3]
                        and a[2]+a[3]<=b[2]+b[3] and a[4]<=b[4])
            assert not any(a!=b and le(a,b) for a in selected for b in selected)
            size = sum(int(w[idx[h]]) for h in selected)
            print("COUNTEREXAMPLE m,s,d,size,bound",m,s,d,size,target,
                  "profiles (00,10,01,11,tail)",selected,flush=True)
            print("missing ((both,left,right,tail),(nine-word vector,tail ones))",
                  [(sh,next(v for M,v in refs.items() if not (M&sol)))
                   for sh,refs in probes],flush=True)
            result = True
    except TimeoutError:
        print("UNRESOLVED",m,s,d,"search nodes,flows",nodes,calls,flush=True)
    finally:
        optimum.cache_clear()
        search.cache_clear()
    return result

# Examine alternative representations of the smallest open (n,d), not
# just the near-middle d. Limit each search separately and label timeouts.
start = monotonic()
cases = [(m,n-2*m,d) for n in range(10,19) for d in reversed(range(4,(n-2)//2+1))
         for m in sorted(set((n//2, min(3,n//2), min(4,n//2),2,1)))]
for m,s,d in cases:
    left = 255-(monotonic()-start)
    if left < 1:
        break
    if all_rules(m,s,d,min(6,left)):
        break
```
