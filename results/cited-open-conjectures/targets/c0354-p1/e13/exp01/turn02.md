```python
from itertools import product as cart
from math import comb, prod
from time import monotonic
import numpy as np
from scipy.sparse import coo_matrix
from scipy.sparse.csgraph import maximum_flow, breadth_first_order

P = Q = 4
D = 17
N = P + D + Q
B = 1260872

def indices(bits):
    while bits:
        t = bits & -bits
        yield t.bit_length()-1
        bits -= t

def bitset(row):
    return int.from_bytes(np.packbits(row, bitorder="little").tobytes(), "little")

def search(sizes, seconds):
    ends = np.cumsum(sizes)
    assert ends[-1] == N and sizes[0] >= P and sizes[-1] >= Q
    profiles = np.array(list(cart(*(range(k+1) for k in sizes))), dtype=np.int16)
    pref = np.cumsum(profiles, axis=1)
    ranks = pref[:, -1]
    peak = np.max(2*pref-ends, axis=1)
    ok = peak >= np.maximum(P, 2*ranks-N+Q)
    profiles, pref, ranks = profiles[ok], pref[ok], ranks[ok]
    m = len(ranks)
    weights = [prod(comb(k,int(x)) for k,x in zip(sizes,z)) for z in profiles]
    # The latest realization in each block minimizes every prefix count.
    # Against another latest realization the surplus is convex within a
    # block, so its maximum is attained at one of the block endpoints.
    adj = []
    for i in range(m):
        bad = np.max(pref+pref[i]-ends, axis=1) < np.maximum(P,ranks+ranks[i]-N+Q)
        assert not bad[i]
        adj.append(bitset(bad))
    lookup = {tuple(map(int,z)):i for i,z in enumerate(profiles)}
    top = []
    for e in (0,1):
        mask = (((1 << (8+e))-1) << P) | (((1 << Q)-1) << (N-Q))
        start = 0
        z = []
        for k in sizes:
            z.append(((mask >> start) & ((1<<k)-1)).bit_count())
            start += k
        top.append(lookup.get(tuple(z)))
    print("blocks",sizes,"eligible orbits",m,"top orbits",top,flush=True)

    def latest(z):
        pos = mask = 0
        for k,x in zip(sizes,z):
            x = int(x)
            mask |= ((1<<x)-1) << (pos+k-x)
            pos += k
        return mask

    last = [latest(z) for z in profiles]
    products = []
    for r in range(9):
        t = 8-r
        prefix = (1 << (P+2*r))-1
        suffix = ((1 << (Q+2*t))-1) << (N-Q-2*t)
        products.append(sum(1<<i for i,mask in enumerate(last)
                            if (mask&prefix).bit_count() >= P+r and
                               (mask&suffix).bit_count() <= t))

    for branch in (None,0,1):
        if branch is not None and top[branch] is None:
            print("branch",branch,"impossible",flush=True)
            continue
        if branch is not None and top[1-branch] == top[branch]:
            print("branch",branch,"impossible: same orbit",flush=True)
            continue
        allowed = (1<<m)-1
        for e,v in enumerate(top):
            if v is not None and e != branch:
                allowed &= ~(1<<v)
        if branch is not None:
            allowed &= ~adj[top[branch]]

        # Equal open conflict neighborhoods are mutually compatible;
        # any optimum takes the whole class or none.
        classes = {}
        for v in indices(allowed):
            classes.setdefault(adj[v]&allowed,[]).append(v)
        groups = list(classes.values())
        wc = [sum(weights[i] for i in g) for g in groups]
        gc = [sum(1<<j for j,g in enumerate(groups) if bad & (1<<g[0]))
              for bad in classes]
        bits = [1<<j for j in range(len(groups))]
        full = (1<<len(groups))-1
        def weight(mask):
            return sum(wc[i] for i in indices(mask))
        def independent(mask):
            return all(not (gc[i]&mask) for i in indices(mask))

        best = -1
        bestmask = 0
        def accept(mask):
            nonlocal best,bestmask
            val = weight(mask)
            if val > best:
                assert independent(mask)
                best,bestmask = val,mask
        for pm in products:
            cand = sum(bits[j] for j,g in enumerate(groups)
                       if any((pm>>i)&1 for i in g))
            if branch is not None:
                cand |= next(bits[j] for j,g in enumerate(groups) if top[branch] in g)
            accept(cand)
        def greedy(free, fixed):
            left = free
            order = sorted(indices(free),
                           key=lambda i: wc[i]/(1+(gc[i]&free).bit_count()), reverse=True)
            for i in order:
                if left & bits[i]:
                    fixed |= bits[i]
                    left &= ~(bits[i]|gc[i])
            accept(fixed)
        greedy(full,0)

        def flowbound(vs, free):
            l = len(vs)
            remap = {v:i for i,v in enumerate(vs)}
            rr,cc,dd = [],[],[]
            total = sum(wc[i] for i in vs)
            for i,v in enumerate(vs):
                rr.extend((2*l,l+i)); cc.extend((i,2*l+1)); dd.extend((wc[v],wc[v]))
                for u in indices(gc[v]&free):
                    rr.append(i); cc.append(l+remap[u]); dd.append(total+1)
            net = coo_matrix((np.asarray(dd,dtype=np.int64),(rr,cc)),
                             shape=(2*l+2,2*l+2)).tocsr()
            flow = maximum_flow(net,2*l,2*l+1)
            residual = net-flow.flow
            residual.eliminate_zeros()
            reach = set(breadth_first_order(residual,2*l,directed=True,
                                             return_predecessors=False))
            take = sum(bits[v] for i,v in enumerate(vs) if i in reach and l+i not in reach)
            drop = sum(bits[v] for i,v in enumerate(vs) if i not in reach and l+i in reach)
            return total-(int(flow.flow_value)+1)//2, take, drop

        deadline = monotonic()+seconds
        nodes = 0
        rootub = weight(full)
        def dfs(free,fixed,fval):
            nonlocal nodes,rootub
            nodes += 1
            if monotonic() >= deadline:
                return False
            iso = sum(bits[i] for i in indices(free) if not (gc[i]&free))
            fixed |= iso
            free ^= iso
            fval += weight(iso)
            if not free:
                accept(fixed)
                return True
            if fval + weight(free) <= best:
                return True
            vs = list(indices(free))
            ub,take,drop = flowbound(vs,free)
            if nodes == 1:
                rootub = fval+ub
            if fval+ub <= best:
                return True
            if take or drop:
                # Bipartite double-cover persistency.
                assert independent(take) and all(
                    not (gc[i] & (free & ~drop)) for i in indices(take))
                return dfs(free&~(take|drop),fixed|take,fval+weight(take))
            greedy(free,fixed)
            if fval+ub <= best:
                return True
            v = max(vs,key=lambda i: min(wc[i],weight(gc[i]&free))
                                      * (gc[i]&free).bit_count())
            return (dfs(free&~(bits[v]|gc[v]),fixed|bits[v],fval+wc[v])
                    and dfs(free&~bits[v],fixed,fval))
        done = dfs(full,0,0)
        chosen = [i for j in indices(bestmask) for i in groups[j]]
        assert sum(weights[i] for i in chosen) == best
        if branch is not None:
            assert top[branch] in chosen
        z = profiles[chosen]
        # Independent check directly from the paper's intersection/union
        # definitions: these minima allow arbitrary arrangements per block.
        for x in z:
            assert np.min(np.maximum(0,z+x-sizes).sum(axis=1)) >= P
            assert np.min(np.maximum(0,np.array(sizes)-z-x).sum(axis=1)) >= Q
        print("branch",branch,"twins",len(groups),"nodes",nodes,
              "verified family",best,"upper",best if done else max(best,rootub),
              "exact optimum" if done else "time-limited","gap to B",B-best,flush=True)
        if best>B:
            print("STRICT WIN: take all realizations of these block profiles:",
                  sizes,z.tolist(),flush=True)
            return True
    return False

for blocks in ((10,2,1,2,10),(8,4,1,4,8),(10,1,1,1,1,1,10),
               (8,2,2,1,2,2,8)):
    if search(blocks,16):
        break
```
