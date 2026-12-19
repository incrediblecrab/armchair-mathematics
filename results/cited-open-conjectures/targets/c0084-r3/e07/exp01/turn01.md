```python
import numpy as np
from collections import defaultdict

def search(typ, n, edges, N, orderW):
    S = range(n)
    full = (1 << n) - 1
    bits = np.array([1 << i for i in S], dtype=np.uint8)
    adj = [[] for _ in S]
    for i, j in edges:
        adj[i-1].append(j-1)
        adj[j-1].append(i-1)

    # Index v=w0*u by v^{-1}rho in simple-coroot pairing coordinates.
    # All pairings have absolute value <=11 in the three root systems.
    place = [1 << (5*i) for i in S]
    delta = [sum(place[j] for j in adj[i]) - 2*place[i] for i in S]
    def coord(k, i):
        return ((k >> (5*i)) & 31) - 16

    layers = [np.array([17*sum(place)], dtype=np.int64)]
    for h in range(N):
        k = layers[-1]
        images = []
        for i in S:
            c = coord(k, i)
            pos = c > 0
            images.append(k[pos] + c[pos]*delta[i])
        layers.append(np.unique(np.concatenate(images)))
    keys = np.concatenate(layers)
    assert len(keys) == orderW and len(layers[-1]) == 1
    idx = np.argsort(keys).astype(np.int32)
    sortedkeys = keys[idx]
    assert np.all(sortedkeys[1:] > sortedkeys[:-1])
    offset = np.r_[0, np.cumsum([len(k) for k in layers])]
    levels = [slice(a,b) for a,b in zip(offset, offset[1:])]
    L = np.repeat(np.arange(N+1, dtype=np.int8), np.diff(offset))
    simple = np.empty((orderW,n), dtype=np.int32)
    dr = np.zeros(orderW, dtype=np.uint8)
    for i in S:
        c = coord(keys, i)
        k = keys + c*delta[i]
        p = np.searchsorted(sortedkeys, k)
        assert np.array_equal(sortedkeys[p], k)
        simple[:,i] = idx[p]
        dr |= (c < 0).astype(np.uint8)*bits[i]

    parent = np.zeros(orderW, dtype=np.int32)
    last = np.zeros(orderW, dtype=np.uint8)
    sup = np.zeros(orderW, dtype=np.uint8)
    dual = np.empty(orderW, dtype=np.int32)
    dual[0] = orderW-1
    for h, sl in enumerate(levels[1:], 1):
        ids = np.arange(sl.start, sl.stop)
        j = np.argmax(L[simple[sl]] < h, axis=1)
        par = simple[ids, j]
        assert np.all(L[par] == h-1)
        parent[sl], last[sl] = par, j
        sup[sl] = sup[par] | bits[j]
        dual[sl] = simple[dual[par], j]
    assert np.all(L[dual] == N-L) and np.all(dr[dual] == (full ^ dr))

    # Each column is right multiplication by one reflection. At x the
    # identical image has literal left label s_{x beta}, not a coset lift.
    R = np.empty((orderW,N), dtype=np.int32)
    R[:,:n] = simple
    roots = [tuple(int(i == j) for i in S) for j in S]
    seen = set(roots)
    for h, b in enumerate(roots):
        for j in S:
            c = 2*b[j] - sum(b[k] for k in adj[j])
            if c >= 0:
                continue
            d = list(b)
            d[j] -= c
            d = tuple(d)
            if d not in seen:
                t = len(roots)
                roots.append(d)
                seen.add(d)
                R[:,t] = simple[R[simple[:,j],h], j]
    assert len(roots) == N
    cover = np.empty_like(R, dtype=bool)
    for sl in levels:
        lengths = L[R[sl]]
        assert np.all((lengths < L[sl,None]).sum(axis=1) == L[sl])
        cover[sl] = lengths + 1 == L[sl,None]

    def word(v):
        a = []
        while v:
            a.append(int(last[v]))
            v = parent[v]
        return a[::-1]
    def fmt(v):
        return ''.join(str(i+1) for i in word(v)) or 'e'
    def nodes(a):
        return tuple(i+1 for i in S if a & (1 << i))
    def subwords(v):
        ok = np.zeros(orderW, dtype=bool)
        ok[0] = True
        for i in word(v):
            ok |= ok[simple[:,i]]
        return ok
    def leftroot(x,h):
        b = list(roots[h])
        for i in reversed(word(x)):
            b[i] -= 2*b[i] - sum(b[j] for j in adj[i])
        if min(b) < 0:
            b = [-c for c in b]
        assert min(b) >= 0 and max(b) > 0
        return tuple(b)
    def certificate(A,p,pz):
        v = 0
        for i in S:
            if A & (1 << i):
                v = simple[v,i]
        x,w,z = map(int,(dual[p],dual[v],dual[pz]))
        inside = subwords(w)
        assert np.array_equal(inside, (sup[dual] & A) == A)
        C = int(dr[x] & dr[w])
        assert inside[x] and inside[z] and subwords(z)[x]
        nb = R[x]
        eligible = np.flatnonzero(inside[nb] & (L[nb] > L[x]) & ((dr[nb] & C) == C))
        deg = lambda u: int(np.count_nonzero(inside[R[u]]))
        assert deg(x) == L[w] < deg(z)
        print("CERT", typ, dict(A=nodes(A), J=nodes(C), x=fmt(x), w=fmt(w), z=fmt(z),
              lengths=tuple(map(int,(L[x],L[w],L[z]))), degrees_xz=(deg(x),deg(z)),
              positive_up_before_maximality=sum(deg(y)>L[w] for y in nb[inside[nb] & (L[nb]>L[x])]),
              eligible_left_root_length_jump_degree=[
                  (leftroot(x,h), int(L[nb[h]]-L[x]), deg(nb[h])) for h in eligible]), flush=True)

    comm = [full ^ ((1<<i) | sum(1<<j for j in adj[i])) for i in S]
    masks = sorted((a for a in range(1,full+1)
                    if all(not (a & (1<<i) and a & (1<<j)) for i in S for j in adj[i])),
                   key=lambda a:(a.bit_count(),a))
    pop = np.array([k.bit_count() for k in range(full+1)], dtype=np.uint8)
    pending = {}
    stats = defaultdict(lambda:np.zeros(13,dtype=np.int64))
    best = None
    failcert = None
    for A in masks:
        k = A.bit_count()
        compatible = full ^ A
        for i in S:
            if A & (1<<i):
                compatible &= comm[i]
        admitted = (sup & A) == A
        ellw = N-k
        degree = np.empty(orderW, dtype=np.int8)
        for sl in levels:
            degree[sl] = np.count_nonzero(admitted[R[sl]], axis=1)
        assert np.all(degree[admitted] >= ellw)
        positive = admitted & (degree > ellw)
        reach = positive.copy()
        for sl in levels[1:]:
            reach[sl] |= admitted[sl] & np.any(cover[sl] & reach[R[sl]], axis=1)
        need = np.flatnonzero(reach & admitted & (degree == ellw))
        visited = pending.pop(A, None)
        st = stats[k]
        st[:4] += (1, admitted.sum(), (admitted & (degree == ellw)).sum(), len(need))

        def witness(p):
            z = p
            while not positive[z]:
                z = R[z,np.flatnonzero(cover[z] & reach[R[z]])[0]]
            return int(z)

        for start in range(0,len(need),4096):
            p = need[start:start+4096]
            nb = R[p]
            C = (full ^ A) & (full ^ dr[p])
            raw = positive[nb] & (L[nb] < L[p,None])
            good = raw & ((dr[nb] & C[:,None]) == 0)
            count = good.sum(axis=1)
            gc = good & cover[p]
            st[4:8] += ((count == 0).sum(), (count == 1).sum(),
                         (~gc.any(axis=1)).sum(), (~(gc & (degree[nb] == ellw+1)).any(axis=1)).sum())
            # Exactly the singly addable cuts that admit this bottom but
            # exclude each proposed detector. Choose the hardest to exclude.
            rm = compatible & sup[p,None] & (full ^ sup[nb])
            cost = np.where(good, pop[rm], 99)
            col = cost.argmin(axis=1)
            lost_by = rm[np.arange(len(p)),col]
            vulnerable = (count > 0) & (lost_by != 0)
            active = (np.ones(len(p),dtype=bool) if k <= 2 else
                      np.zeros(len(p),dtype=bool) if visited is None else visited[p])
            st[8:11] += (vulnerable.sum(), active.sum(), (active & vulnerable).sum())
            for i in S:
                if not compatible & (1<<i):
                    continue
                take = active & vulnerable & ((lost_by & bits[i]) != 0)
                if take.any():
                    B = A | (1<<i)
                    if B not in pending:
                        pending[B] = np.zeros(orderW,dtype=bool)
                    pending[B][p[take]] = True
                    st[11] += take.sum()
            st[12] += (~(gc & (rm == 0)).any(axis=1)).sum()
            if failcert is None and np.any(count == 0):
                px = int(p[np.flatnonzero(count == 0)[0]])
                failcert = (A,px,witness(px))
            unique = np.flatnonzero(count == 1)
            if unique.size:
                rawcounts = raw[unique].sum(axis=1)
                j = int(unique[rawcounts.argmax()])
                score = (k,int(raw[j].sum()),int(vulnerable[j]),-int(L[p[j]]))
                if best is None or score > best[0]:
                    px = int(p[j])
                    best = (score,A,px,witness(px))
    print(typ, "columns: cuts tops admitted zero need failures unique noCover noDefect1Cover",
          "noPermanentDetector activeNeeds activeBranching generatedBranches noPermanentCover", flush=True)
    for k, row in sorted(stats.items()):
        print(k, *map(int,row), flush=True)
    if failcert:
        print("FAILURE", flush=True)
        certificate(*failcert)
    elif best:
        print("Unique-detector example; NOT a failure:", flush=True)
        certificate(*best[1:])

for name,n,N,orderW in [('D6',6,30,23040),('E6',6,36,51840),('D7',7,42,322560)]:
    if name.startswith('D'):
        edges = [(i,i+1) for i in range(1,n-2)] + [(n-2,n-1),(n-2,n)]
    else:
        edges = [(1,2),(2,3),(3,4),(4,5),(3,6)]
    search(name,n,edges,N,orderW)
```
