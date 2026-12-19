```python
from collections import Counter, deque
from functools import lru_cache

# Let the new item's report positions change along the outward path.
# Identify S and T by deleting the new item, not by fixing its slots.
rows = """
3209685a714 0213465879a 2306985a714 0213465897a 2036985a714
52049317a86 0214356789a 25043917a86 0214356789a 20453197a86
7106954382a 0123546789a 1706549382a 0123546789a 1075643982a
1a065849327 0123564789a 1a056849327 0125364879a 10a56849327
6283510a497 2031456789a 2683150a497 2031456789a 26381054a97
03259476a18 0213456789a 03259476a18 0231456798a 03254976a18
06931584a27 0132456789a 06931584a27 0132456879a 06319584a27
31a25406987 1203456789a 1325a406987 1230456789a 132540a6987
""".strip().splitlines()

X = bytes([11])
ID = bytes(range(11))
bit = tuple(1 << x for x in range(12))

@lru_cache(131072)
def rr(p,q):
    a = b = used = own = turn = 0
    for t in range(len(p)):
        if t & 1:
            while bit[q[b]] & used:
                b += 1
            g = q[b]
            b += 1
        else:
            while bit[p[a]] & used:
                a += 1
            g = p[a]
            a += 1
            own |= bit[g]
        used |= bit[g]
        if g == 11:
            turn = t+1
    return own,turn

@lru_cache(32768)
def cuts(row):
    return tuple(row[:j]+row[j:j+2][::-1]+row[j+2:] for j in range(len(row)-1))

def cut(z,i,k):
    s = cuts(z[i])[k]
    return (z[0],s) if i else (s,z[1])

@lru_cache(512)
def prefixes(row):
    f = 0
    a = []
    for x in row[:-1]:
        f |= bit[x]
        a.append(f)
    return tuple(a)

def profitable(pre,i,old,new):
    if i:
        old,new = new,old  # agent 2 receives the complement
    return any((new & f).bit_count() > (old & f).bit_count() for f in pre)

def graph(root):
    pre = tuple(map(prefixes,root))
    states = [root]
    ids = {root:0}
    out = []
    for z in states:
        old = rr(*z)[0]
        dest = []
        for i in range(2):
            for k,s in enumerate(cuts(z[i])):
                w = (z[0],s) if i else (s,z[1])
                new = rr(*w)[0]
                if old != new and profitable(pre[i],i,old,new):
                    v = ids.get(w)
                    if v is None:
                        v = ids[w] = len(states)
                        states.append(w)
                    dest.append((v,11 not in (s[k],s[k+1])))
        out.append(dest)
    return states,out

def lift(z,a,b):
    return tuple(r[:k]+X+r[k:] for r,k in zip(z,(a,b)))

def projection(z):
    return tuple(r.replace(X,b"") for r in z)

def distances(states,out,S,base_edges):
    # Max number of old-old cuts since a lift of S. In the second DP every
    # nontrivial projected cut must itself be an edge of the 11-item graph.
    n = len(states)
    pr = [projection(z) for z in states]
    indeg = [0]*n
    for edges in out:
        for v,_ in edges:
            indeg[v] += 1
    todo = deque(j for j in range(n) if indeg[j]==0)
    d = [0 if p==S else -1 for p in pr]
    db = d.copy()
    visited = 0
    while todo:
        u = todo.popleft()
        visited += 1
        for v,oldcut in out[u]:
            if d[u]>=0:
                d[v] = max(d[v],d[u]+oldcut)
            if db[u]>=0 and (not oldcut or (pr[u],pr[v]) in base_edges):
                db[v] = max(db[v],db[u]+oldcut)
            indeg[v] -= 1
            if indeg[v]==0:
                todo.append(v)
    assert visited==n
    return pr,d,db

total = Counter()
examples = {}
for group,line in enumerate(rows):
    q,p0,q0,p1,q1 = [bytes(int(h,16) for h in s) for s in line.split()]
    base,S,T = (ID,q),(p0,q0),(p1,q1)
    vs,es = graph(base)
    base_edges = {(vs[u],vs[v]) for u,edges in enumerate(es) for v,_ in edges}
    blocked = []
    for i in range(2):
        for k in range(10):
            x,y = T[i][k:k+2]
            if S[i].index(x)>S[i].index(y) and (T,cut(T,i,k)) not in base_edges:
                blocked.append((i,k))
    def flips(root,z):
        old,t = rr(*z)
        for i,k in blocked:
            pos = z[i].index(11)
            if pos == k+1:
                continue
            j = k+int(pos<=k)
            w = cut(z,i,j)
            new,tt = rr(*w)
            if profitable(prefixes(root[i]),i,old,new):
                yield i,j,t,tt,old,new

    groupstats = Counter()
    for a in range(12):
        for b in range(12):
            root = lift(base,a,b)
            states,out = graph(root)
            pr,d,db = distances(states,out,S,base_edges)
            sl,tl = lift(S,a,b),lift(T,a,b)
            fixed = list(flips(root,tl))
            flags = set()
            if fixed:
                flags.add("fixed_flip")
                if sl in states:
                    flags.add("fixed_flip_S_reachable")
                if tl in states:
                    flags.add("fixed_flip_T_reachable")
            for u,z in enumerate(states):
                if pr[u]!=T:
                    continue
                flags.add("some_T_reachable")
                if d[u]>=9:
                    flags.add("outward9_oldcuts")
                if db[u]>=9:
                    flags.add("outward9_projected")
                for i,j,t,tt,old,new in flips(root,z):
                    flags.add("reachable_T_flip")
                    if t!=tt:
                        flags.add("reachable_T_flip_turn_diff")
                    if d[u]>=0:
                        flags.add("outward_any_and_flip")
                    if d[u]>=9:
                        flags.add("outward9_and_flip")
                    if db[u]>=9:
                        flags.add("projected9_and_flip")
                    key = (d[u]>=0,d[u]>=9,db[u]>=9,t!=tt)
                    examples.setdefault(key,(group,a,b,tuple(r.index(11) for r in z),
                                             i,j,t,tt,old,new,d[u],db[u]))
            groupstats.update(flags)
            groupstats.update(V=len(states),E=sum(map(len,out)),lifts=1)
    total.update(groupstats)
    print("group",group,dict(sorted(groupstats.items())),flush=True)
assert (total["V"],total["E"],total["fixed_flip"])==(139446,280339,15)
print("TOTAL",dict(sorted(total.items())))
print("reachable flip examples: group, truth slots, T slots, mover and cut (0-based),"
      " take turns (1-based), agent-1 masks, two outward lengths:",examples)
```
