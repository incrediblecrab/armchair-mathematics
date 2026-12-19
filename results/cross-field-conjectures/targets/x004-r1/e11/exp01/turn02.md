```python
from collections import Counter, deque
from functools import lru_cache

# q, S1, S2, T1, T2 in the order selected in turn 1; b is the new item.
data = """
3209685a714 0213465879a 2306985a714 0213465897a 2036985a714
52049317a86 0214356789a 25043917a86 0214356789a 20453197a86
7106954382a 0123546789a 1706549382a 0123546789a 1075643982a
1a065849327 0123564789a 1a056849327 0125364879a 10a56849327
6283510a497 2031456789a 2683150a497 2031456789a 26381054a97
03259476a18 0213456789a 03259476a18 0231456798a 03254976a18
06931584a27 0132456789a 06931584a27 0132456879a 06319584a27
31a25406987 1203456789a 1325a406987 1230456789a 132540a6987
""".strip().splitlines()
expected_masks = [(435,435),(467,459),(1325,1309),(221,189),
                  (669,663),(343,455),(159,407),(407,455)]
X = 1 << 11
ID = tuple(1 << j for j in range(11))
G = sum(8 << (4*j) for j in range(11))

def decode(s):
    r = tuple(1 << int(x,16) for x in s)
    assert sorted(r) == list(ID)
    return r

def put(r,k):
    return r[:k] + (X,) + r[k:]

def lift(z,a,b):
    return put(z[0],a),put(z[1],b)

@lru_cache(32768)
def swap(r,k):
    return r[:k] + (r[k+1],r[k]) + r[k+2:]

def cut(z,i,k):
    return (z[0],swap(z[1],k)) if i else (swap(z[0],k),z[1])

def reference(z):
    used = own = tx = 0
    for t in range(len(z[0])):
        x = next(x for x in z[t%2] if not used & x)
        used |= x
        if not t%2:
            own |= x
        if x == X:
            tx = t+1
    return own,tx

def gainvec(row,i,old,new):
    d = 0
    D = []
    for x in row[:-1]:
        d += int(bool(new & x)) - int(bool(old & x))
        D.append(-d if i else d)
    return tuple(D)

@lru_cache(128)
def counts(row):
    # Packed true-prefix counts of the stored agent-1 mask.
    weights = {x:sum(1 << (4*h) for h in range(j,11)) for j,x in enumerate(row)}
    tab = [0]*4096
    for mask in range(1,4096):
        x = mask & -mask
        tab[mask] = tab[mask-x] + weights[x]
    return tab

def suffix(p,q,a,b,used,own,t):
    for h in range(t,12):
        if h & 1:
            while q[b] & used:
                b += 1
            used |= q[b]
            b += 1
        else:
            while p[a] & used:
                a += 1
            own |= p[a]
            used |= p[a]
            a += 1
    return own

def moves(z,old,tabs):
    p,q = z
    a = b = used = own = 0
    for t in range(12):
        i = t & 1
        if i:
            while q[b] & used:
                b += 1
            row,k = q,b
        else:
            while p[a] & used:
                a += 1
            row,k = p,a
        x = row[k]
        # At first divergence the mover picks x in the original trace.
        # The cut must be immediately below x and the lower item must remain.
        if k < 11 and not (used & row[k+1]):
            y = row[k+1]
            # Once y is picked, the two orders restricted to remaining items
            # coincide. Keep the mover's pointer at x, which is still available.
            new = suffix(p,q,a,b,used|y,own if i else own|y,t+1)
            tab = tabs[i]
            delta = tab[old]-tab[new] if i else tab[new]-tab[old]
            if G & ~(G-delta):
                yield cut(z,i,k),new,(x == X or y == X)
        used |= x
        if i:
            b += 1
        else:
            own |= x
            a += 1
    assert own == old

def graph(root,check):
    states = [root]
    ids = {root:0}
    masks = [reference(root)[0]]
    out = []
    deg = [0]
    xe = 0
    tabs = tuple(map(counts,root))
    for u,z in enumerate(states):
        dst = []
        for w,new,xc in moves(z,masks[u],tabs):
            v = ids.get(w)
            if v is None:
                v = ids[w] = len(states)
                states.append(w)
                deg.append(0)
                masks.append(new)
            else:
                assert new == masks[v]
            deg[v] += 1
            dst.append(v)
            xe += xc
        if check and u < 20:
            slow = set()
            for i in range(2):
                for k in range(11):
                    w = cut(z,i,k)
                    new = reference(w)[0]
                    if max(gainvec(root[i],i,masks[u],new)) > 0:
                        slow.add((w,new))
            assert slow == {(states[v],masks[v]) for v in dst}
        out.append(dst)
    Q = deque(j for j,d in enumerate(deg) if not d)
    order = []
    depth = [0]*len(states)
    while Q:
        u = Q.popleft()
        order.append(u)
        for v in out[u]:
            depth[v] = max(depth[v],depth[u]+1)
            deg[v] -= 1
            if not deg[v]:
                Q.append(v)
    return ids,out,order,max(depth),xe

def pathlen(s,t,order,out):
    d = [-1]*len(out)
    d[s] = 0
    for u in order:
        if u == t:
            return d[u]
        if d[u] >= 0:
            h = d[u]+1
            for v in out[u]:
                if h > d[v]:
                    d[v] = h
    raise AssertionError

total = Counter()
normalized = set()
cycles = []
examples = {}
for group,line in enumerate(data):
    q,sp,sq,tp,tq = map(decode,line.split())
    base,S,T = (ID,q),(sp,sq),(tp,tq)
    oldS,oldT = reference(S)[0],reference(T)[0]
    assert (oldS,oldT) == expected_masks[group]
    # All blocked first steps from T that reduce its Kendall distance to S.
    blocked = []
    for i in range(2):
        for k in range(10):
            x,y = T[i][k:k+2]
            if S[i].index(x) < S[i].index(y):
                continue
            U = cut(T,i,k)
            D = gainvec(base[i],i,oldT,reference(U)[0])
            if max(D) <= 0:
                blocked.append((i,k,U,D))
    stats = Counter()
    longest = largest = 0
    for a in range(12):
        for b in range(12):
            root,sl,tl = (lift(z,a,b) for z in (base,S,T))
            normalized.add(tuple(root[0].index(x) for x in root[1]))
            ids,out,order,L,xe = graph(root,a == b)
            n = len(out)
            stats.update(lifts=1,V=n,E=sum(map(len,out)),x_edges=xe,
                         lifts_moving_x=int(xe>0))
            largest = max(largest,n)
            if len(order) != n:
                import networkx as nx
                gg = nx.DiGraph()
                gg.add_nodes_from(range(n))
                gg.add_edges_from((u,v) for u,js in enumerate(out) for v in js)
                sizes = sorted(len(c) for c in nx.strongly_connected_components(gg)
                               if len(c)>1)
                cycles.append((group,a,b,n,sizes))
                print("SCC",cycles[-1],flush=True)
                continue
            longest = max(longest,L)
            pl = pathlen(ids[sl],ids[tl],order,out) if sl in ids and tl in ids else -1
            stats["outward_any"] += pl >= 0
            stats["outward9"] += pl >= 9
            lit = reference(tl)
            flips = []
            for i,k,U,D in blocked:
                pos = (a,b)[i]
                if pos == k+1:
                    continue
                ul = lift(U,a,b)
                assert ul == cut(tl,i,k+int(pos <= k))
                liu = reference(ul)
                DD = gainvec(root[i],i,lit[0],liu[0])
                if max(DD) > 0:
                    flips.append(lit[1] != liu[1])
                    label = (pl>=9,lit[1]!=liu[1])
                    if label not in examples:
                        examples[label] = (group,a,b,i,k,pl,lit,liu,D,DD)
            stats["first_flip"] += bool(flips)
            stats["first_flip_turn_diff"] += any(flips)
            stats["outward9_and_flip"] += pl >= 9 and bool(flips)
            stats["outward9_and_flip_turn_diff"] += pl >= 9 and any(flips)
    total.update(stats)
    print("group",group,"base_blocked_first",len(blocked),"maxV",largest,
          "longest",longest,dict(stats),flush=True)
print("TOTAL",dict(total),"distinct normalized lifts",len(normalized))
print("nontrivial SCC cases (group, insertion slots zero-based, n, sizes):",cycles)
print("first-flip examples keyed by (outward9, different take turns):",examples)
```
