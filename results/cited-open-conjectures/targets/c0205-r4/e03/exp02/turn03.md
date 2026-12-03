```python
from collections import Counter, defaultdict
from itertools import combinations
from functools import lru_cache
import json, shutil, subprocess, time
import networkx as nx
import numpy as np

# Generate and search in the same process: nothing depends on a previous run.
start = time.monotonic()
expected = {4:1, 6:2, 8:5, 10:19, 12:85, 14:509}
levels = {4:[tuple(combinations(range(4), 2))]}
geng = shutil.which("geng") or shutil.which("nauty-geng")

def generate(n):
    if geng:
        data = subprocess.check_output([geng, "-cq", "-d3", "-D3", str(n)])
        return [tuple(nx.from_graph6_bytes(s).edges()) for s in data.splitlines()]
    reps, buckets = [], defaultdict(list)
    def add(edges):
        edges = tuple(sorted((min(a,b), max(a,b)) for a,b in edges))
        g = nx.Graph()
        g.add_nodes_from(range(n))
        g.add_edges_from(edges)
        if not nx.is_connected(g):
            return
        assert len(edges) == len(set(edges)) == 3*n//2
        assert all(g.degree(v) == 3 and not g.has_edge(v,v) for v in g)
        A = np.zeros((n,n), dtype=np.int64)
        x,y = np.array(edges).T
        A[x,y] = A[y,x] = 1
        P = A @ A
        diag = []
        for _ in range(3,n+1):
            P = P @ A
            diag.append(P.diagonal().tolist())
        labels = list(zip(*diag))
        key = tuple(sorted(labels))
        for v in range(n):
            g.nodes[v]["walks"] = labels[v]
        for h in buckets[key]:
            if hasattr(nx, "vf2pp_is_isomorphic"):
                same = nx.vf2pp_is_isomorphic(g,h,node_label="walks")
            else:
                same = nx.is_isomorphic(g,h,node_match=lambda a,b:a["walks"] == b["walks"])
            if same:
                return
        buckets[key].append(g)
        reps.append(edges)

    x,y = n-2,n-1
    def insert(E,i,j):
        a,b = E[i]
        c,d = E[j]
        add([e for t,e in enumerate(E) if t not in (i,j)] +
            [(a,x),(b,x),(c,y),(d,y),(x,y)])
    for E in levels[n-2]:
        for i,j in combinations(range(len(E)),2):
            insert(E,i,j)
    for m in range(4,(n-2)//2+1,2):
        for L in levels[m]:
            for R in levels[n-2-m]:
                E = L + tuple((a+m,b+m) for a,b in R)
                for i in range(len(L)):
                    for j in range(len(L),len(E)):
                        insert(E,i,j)
    if n-4 in levels:
        a,b,c,d = range(n-4,n)
        for E in levels[n-4]:
            for i,(u,v) in enumerate(E):
                add(E[:i]+E[i+1:]+((u,a),(a,b),(a,c),(b,c),(b,d),(c,d),(d,v)))
    idx = 0
    while len(reps) < expected[n] and idx < len(reps):
        E = reps[idx]
        idx += 1
        edges = set(E)
        for i,j in combinations(range(len(E)),2):
            a,b = E[i]
            c,d = E[j]
            if len({a,b,c,d}) != 4:
                continue
            for s,t in [(c,d),(d,c)]:
                if tuple(sorted((a,s))) not in edges and tuple(sorted((b,t))) not in edges:
                    add(E[:i]+E[i+1:j]+E[j+1:]+((a,s),(b,t)))
    return reps

def bits(x):
    while x:
        b = x & -x
        yield b.bit_length()-1
        x ^= b

def reach(adj, live, source):
    seen = todo = 1 << source
    while todo:
        b = todo & -todo
        todo ^= b
        new = adj[b.bit_length()-1] & live & ~seen
        todo |= new
        seen |= new
    return seen

def parts(adj, live):
    result = []
    while live:
        p = reach(adj,live,(live & -live).bit_length()-1)
        result.append(p)
        live ^= p
    return result

def unions(parts):
    out = [0]
    for p in parts:
        out += [s | p for s in out]
    return out

def matchings(eligible, mask, n, prefix=()):
    if not mask:
        yield prefix
        return
    b = mask & -mask
    u = b.bit_length()-1
    rest = mask ^ b
    for v in bits(rest & eligible[u]):
        yield from matchings(eligible, rest ^ (1<<v), n, prefix+(n*u+v,))

def tables(m):
    K = 1 << (m-1)
    allbits = (1 << K)-1
    no_lr, no_rl, unique = [], [], []
    for code in range(3**m):
        pos = neg = 0
        for i in range(m):
            code,t = divmod(code,3)
            if t == 1:
                pos |= 1<<i
            elif t == 2:
                neg |= 1<<i
        left = right = 0
        sole = [0]*m
        for o in range(K):
            flip = o << 1  # fix edge 0 in reference direction
            lr = (pos & ~flip) | (neg & flip)
            rl = (neg & ~flip) | (pos & flip)
            bit = 1 << o
            if not lr:
                left |= bit
            if not rl:
                right |= bit
            for z in (lr,rl):
                if z and not z & (z-1):
                    sole[z.bit_length()-1] |= bit
        no_lr.append(left)
        no_rl.append(right)
        unique.append(sole)
    a,b,w = (np.array(x,dtype=np.uint64) for x in (no_lr,no_rl,unique))
    return np.uint64(allbits), a, b, np.uint64(allbits) ^ (a|b), w

pop8 = np.array([i.bit_count() for i in range(256)],dtype=np.uint8)
def pop(a):
    return int(pop8[np.ascontiguousarray(a).view(np.uint8)].sum(dtype=np.int64))

def expand(a,K):
    b = np.ascontiguousarray(a,dtype="<u8").view(np.uint8).reshape(-1,8)
    return np.unpackbits(b, axis=1, bitorder="little")[:,:K]

def orient(row,o,n):
    added = []
    for j,e in enumerate(row):
        u,v = divmod(int(e),n)
        if (o<<1) & (1<<j):
            u,v = v,u
        added.append((u,v))
    return added

def direct(adj, added, dels):
    n = len(adj)
    full = (1<<n)-1
    out = adj.copy()
    assert sorted(x for e in added for x in e) == list(range(n))
    for u,v in added:
        assert not out[u] & (1<<v)
        out[u] |= 1<<v
    inc = [sum(1<<u for u in range(n) if out[u] & (1<<v)) for v in range(n)]
    checks = Counter()
    for S in dels:
        live = full ^ S
        root = (live & -live).bit_length()-1
        assert reach(out,live,root) == reach(inc,live,root) == live
        checks[S.bit_count()] += 1
    disp, witnesses = [], []
    for u in range(n):
        for v in list(bits(out[u])):
            out[u] ^= 1<<v
            for S in dels:
                if S & ((1<<u)|(1<<v)):
                    continue
                L = reach(out,full^S,u)
                if not L & (1<<v):
                    R = full ^ S ^ L
                    assert not any(out[x] & R for x in bits(L))
                    witnesses.append([u,v,S,L])
                    break
            else:
                disp.append((u,v))
            out[u] |= 1<<v
    return dict(core_masks=adj, added=added, out_masks=out,
                degrees_in_out=[[inc[v].bit_count(),out[v].bit_count()] for v in range(n)],
                strong_checks_by_deletion_size=dict(checks), dispensable=disp,
                witnesses_uv_deletedMask_reachableMask=witnesses)

def search(n):
    m, full = n//2, (1<<n)-1
    K = 1<<(m-1)
    all_o, no_lr, no_rl, both, unique = tables(m)
    weights = np.array([3**i for i in range(m)],dtype=np.uint16)
    dels = [sum(1<<v for v in S) for k in range(3) for S in combinations(range(n),k)]
    stats, added_hist, core_hist = Counter(), Counter(), Counter()
    best, most, minimizer, peak = 3*n+1, -1, None, None
    for core_id,E in enumerate(levels[n]):
        adj = [0]*n
        for u,v in E:
            adj[u] |= 1<<v
            adj[v] |= 1<<u
        assert all(a.bit_count()==3 for a in adj) and parts(adj,full)==[full]
        eligible, cuts = [0]*n, []
        for S in dels:
            live = full ^ S
            ps = parts(adj,live)
            if len(ps)==1:
                continue
            for p in ps:
                for v in bits(p):
                    eligible[v] |= live ^ p
            for extra in unions(ps[1:]):
                L = ps[0] | extra
                if L != live:
                    cuts.append((L,live^L))
        stats["cores"] += 1
        stats["cores_with_separator"] += bool(cuts)
        if not all(eligible):
            continue
        assert all(not eligible[v] & (adj[v]|(1<<v)) for v in range(n))
        M = np.array(list(matchings(eligible,full,n)),dtype=np.uint16)
        nm = len(M)
        if not nm:
            continue
        stats["cores_with_matching"] += 1
        stats["matchings"] += nm
        stats["orientations"] += nm*K

        def code(L,R,rows):
            p = np.array([(L>>v)&1 for v in range(n)],dtype=np.uint16)
            q = np.array([(R>>v)&1 for v in range(n)],dtype=np.uint16)
            return (p[:,None]*q + 2*q[:,None]*p).ravel()[rows] @ weights

        strong = np.full(nm,all_o,dtype=np.uint64)
        witnessed = np.zeros((nm,m),dtype=np.uint64)
        for L,R in cuts:
            t = code(L,R,M)
            strong &= both[t]
            witnessed |= unique[t]
        count_strong = pop(strong)
        stats["strong"] += count_strong
        stats["cores_with_strong"] += bool(count_strong)
        if not count_strong:
            continue

        # Bit-sliced counts of witnessed matching arcs, one count per orientation.
        b0,b1,b2 = (np.zeros_like(strong) for _ in range(3))
        for w in witnessed.T:
            carry = b0 & w
            b0 ^= w
            b2 ^= b1 & carry
            b1 ^= carry
        for j in range(m+1):
            mask = strong.copy()
            for h,b in enumerate((b0,b1,b2)):
                mask &= b if j & (1<<h) else ~b
            cnt = pop(mask)
            if cnt:
                added_hist[j] += cnt
                if j > most:
                    most = j
                    i = int(np.flatnonzero(mask)[0])
                    o = next(bits(int(mask[i])))
                    peak = (adj,orient(M[i],o,n),core_id)
        good = strong & np.bitwise_and.reduce(witnessed,axis=1)
        count_good = pop(good)
        if not count_good:
            continue
        stats["strong_all_added_critical"] += count_good
        stats["cores_with_strong_all_added_critical"] += 1
        active = good != 0
        M, good = M[active], good[active]
        stats["matchings_with_strong_all_added_critical"] += len(M)
        valid = expand(good,K).astype(bool)
        bad = np.zeros(valid.shape,dtype=np.uint8)
        for u,v in E:
            H = adj.copy()
            H[u] ^= 1<<v
            H[v] ^= 1<<u
            uv,vu = np.zeros_like(good),np.zeros_like(good)
            for S in dels:
                if S & ((1<<u)|(1<<v)):
                    continue
                live = full ^ S
                U = reach(H,live,u)
                if U & (1<<v):
                    continue
                V = reach(H,live,v)
                for extra in unions(parts(H,live ^ U ^ V)):
                    L = U | extra
                    t = code(L,live^L,M)
                    uv |= no_lr[t]
                    vu |= no_rl[t]
            bad += expand(good & ~uv,K)
            bad += expand(good & ~vu,K)
        values, counts = np.unique(bad[valid],return_counts=True)
        core_hist.update({int(v):int(c) for v,c in zip(values,counts)})
        lo = int(values[0])
        if lo < best:
            best = lo
            i,o = map(int,np.argwhere(valid & (bad==best))[0])
            minimizer = (adj,orient(M[i],o,n),core_id)
            print("new minimum",n,best,"core",core_id,flush=True)

    assert stats["matchings"] == {12:11912,14:471522}[n]
    assert sum(added_hist.values()) == stats["strong"]
    assert sum(core_hist.values()) == added_hist[m] == stats["strong_all_added_critical"]
    print("ORDER",n,"counts",dict(stats),"critical_added_hist_among_strong",dict(sorted(added_hist.items())),
          "dispensable_core_hist_among_all_added_critical",dict(sorted(core_hist.items())),
          "seconds",round(time.monotonic()-start,1),flush=True)
    obj = minimizer or peak
    if obj is not None:
        adj,added,core_id = obj
        cert = direct(adj,added,dels)
        disp = set(cert["dispensable"])
        assert m-len(disp.intersection(added)) == most
        if minimizer:
            assert not disp.intersection(added) and len(disp) == best
        if best != 0:
            del cert["witnesses_uv_deletedMask_reachableMask"]
        print("DIRECT",n,"core",core_id,json.dumps(cert,separators=(",",":")),flush=True)

for n in (6,8,10,12,14):
    levels[n] = generate(n)
    assert len(levels[n]) == expected[n], (n,len(levels[n]))
    print("CENSUS",n,len(levels[n]),"seconds",round(time.monotonic()-start,1),flush=True)
    if n >= 12:
        search(n)
```
