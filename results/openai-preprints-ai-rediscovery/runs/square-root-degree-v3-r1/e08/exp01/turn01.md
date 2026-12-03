```python
from math import comb, factorial, isqrt
from collections import defaultdict, Counter
from bisect import bisect_right
import networkx as nx
import numpy as np

# First relaxation of the orbit-bit search: keep the exact set of attainable
# counts on EVERY edge layer, and all degree equations averaged by edge count.
# If L_k is the number of positive labeled graphs with k edges, then
#   L(z) = sum_k L_k z^k = (1+z)^(n-D) h(z),  deg h <= D.
# Indeed each degree-j Newton monomial contributes z^j (1+z)^(n-j).
# For odd D the first and last (D+1)/2 layers uniquely determine integral h.
def choose(n, k):
    return comb(n, k) if 0 <= k <= n else 0

def limits(n):
    U = sum(comb(n,k)*abs(1+n-2*k) for k in range(n+1))
    return U, [d for d in range(1,n+1,2) if d*(1 << (2*n)) < U*U]

for m in (6,7,8):
    n = comb(m,2)
    print("order", m, "unconstrained numerator and eligible degrees", limits(n), flush=True)

atlas = nx.graph_atlas_g()
def layer_domains(m):
    n = comb(m,2)
    layers = defaultdict(list)
    for G in atlas:
        k = G.number_of_edges()
        if len(G) != m or 2*k > n:
            continue
        if k == 0:
            sz = 1
        else:
            aut = sum(1 for _ in nx.algorithms.isomorphism.GraphMatcher(G,G).isomorphisms_iter())
            assert factorial(m) % aut == 0
            sz = factorial(m)//aut
        layers[k].append(sz)
    dom = []
    for k in range(n+1):
        sizes = layers[min(k,n-k)]
        assert sum(sizes) == comb(n,k)
        bits = 1
        for s in sizes:
            bits |= bits << s
        vals = np.unpackbits(np.frombuffer(bits.to_bytes((bits.bit_length()+7)//8, "little"),
                                           dtype=np.uint8), bitorder="little")
        dom.append(np.flatnonzero(vals).tolist())
    return dom

def search(n,D,ds,side_cap=120000,pair_cap=70000000):
    U, _ = limits(n)
    target = isqrt(D << (2*n))+1
    budget = U-target
    r = (D+1)//2
    t = n-D
    ks = list(range(r,n+1-r))
    mid = [np.zeros(comb(n,k)+1, dtype=bool) for k in ks]
    for k,mask in zip(ks,mid):
        mask[ds[k]] = True

    # Charge exact loss relative to the unconstrained threshold. Enumerate
    # endpoint flips, not all unrestricted integer quotient coefficients.
    def side(right):
        weights = [2*abs(1+n-2*(n-i if right else i)) for i in range(r)]
        ways = {0:1}
        for i,w in enumerate(weights):
            new = Counter()
            for loss,cnt in ways.items():
                for v in ds[i][:bisect_right(ds[i],(budget-loss)//w)]:
                    new[loss+w*v] += cnt
            ways = new
            if sum(ways.values()) > side_cap:
                return None
        rows = []
        def rec(i,loss,h):
            if i == r:
                contrib = [sum(a*choose(t,(n-k if right else k)-j)
                               for j,a in enumerate(h)) for k in ks]
                mom = sum((1+D-2*(D-j if right else j))*a for j,a in enumerate(h))
                rows.append([loss,mom,*contrib])
                return
            w = weights[i]
            offset = sum(a*choose(t,i-j) for j,a in enumerate(h))
            for v in ds[i][:bisect_right(ds[i],(budget-loss)//w)]:
                L = v if right else comb(n,i)-v
                rec(i+1,loss+w*v,h+[L-offset])
        rec(0,0,[])
        return np.array(rows,dtype=np.int64)

    A,B = side(False),side(True)
    if A is None or B is None:
        return "side enumeration cap (not an exclusion)"
    # Search on the most selective central-layer interval, with exact integer
    # endpoints. All remaining membership, loss, and gain tests are integral.
    best = None
    for j,k in enumerate(ks):
        order = np.argsort(B[:,2+j])
        bs = B[order,2+j]
        lo = np.searchsorted(bs,-A[:,2+j])
        hi = np.searchsorted(bs,comb(n,k)-A[:,2+j],side="right")
        cost = int((hi-lo).sum())
        if best is None or cost < best[0]:
            best = (cost,order,lo,hi)
    cost,order,los,his = best
    if cost > pair_cap:
        return ("pair cap (not an exclusion)",len(A),len(B),cost)
    B = B[order]
    hits, maxnum, example = 0,None,None
    for a,l,u in zip(A,los,his):
        b = B[l:u]
        nums = ((a[1]+b[:,1]) << (n-D+1)) - (1<<n)
        take = (a[0]+b[:,0] <= budget) & (nums >= target)
        for j,mask in enumerate(mid):
            if not np.any(take):
                break
            v = a[2+j]+b[:,2+j]
            inrange = (0<=v)&(v<len(mask))
            take &= inrange
            ii = np.flatnonzero(take)
            take[ii] = mask[v[ii]]
        ii = np.flatnonzero(take)
        hits += len(ii)
        if len(ii):
            i = ii[np.argmax(nums[ii])]
            if maxnum is None or nums[i] > maxnum:
                maxnum = int(nums[i])
                example = (a[2:]+b[i,2:]).tolist()
    return dict(endpoint_counts=(len(A),len(B)), pairs_after_interval=cost,
                passing_layer_profiles=hits, best_passing_numerator=maxnum,
                best_middle_counts=example)

for m in (6,7):
    n = comb(m,2)
    ds = layer_domains(m)
    print("layer-domain sizes",m,[len(v) for v in ds[:n//2+1]],flush=True)
    for D in limits(n)[1]:
        if m == 7 and D > 9:
            continue
        print("search",m,D,search(n,D,ds),flush=True)
```
