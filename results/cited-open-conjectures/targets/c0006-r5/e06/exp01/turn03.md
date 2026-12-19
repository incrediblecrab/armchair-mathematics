```python
from pathlib import Path
import sys, json
from itertools import product
from collections import Counter, defaultdict
import networkx as nx

wd = Path("anchor33_0rs_ngr9").resolve()
sys.path.insert(0, str(wd))
from anchor import rowcases

def tables(i, a, b, anch, masks, columns, budget):
    # Reserve one actual anchor vertex. Enumerate multisets, not labelled twins.
    allowed = []
    for m in masks[i]:
        xs = [x for x in range(len(columns)) if m >> x & 1]
        loss = sum(max((columns[x][j] for x in xs), default=0)
                   for j in ((i-1)%5, (i+1)%5))
        cost = max(0, b[i] - len(xs) + loss)
        if cost <= budget:
            allowed.append((m, cost))
    if not any(m == anch[i] for m, c in allowed):
        return
    n = a[i]-1
    target = tuple(col[i] - ((anch[i] >> x) & 1) for x,col in enumerate(columns))
    # If a marginal is 0 or n, the corresponding bit is fixed.
    allowed = [(m,c) for m,c in allowed if all(
        0 <= t - ((m >> x) & 1) <= n-1 for x,t in enumerate(target))] if n else []
    suffix_or, suffix_and = [0]*(len(allowed)+1), [0]*(len(allowed)+1)
    suffix_and[-1] = (1 << len(columns))-1
    for j in reversed(range(len(allowed))):
        suffix_or[j] = suffix_or[j+1] | allowed[j][0]
        suffix_and[j] = suffix_and[j+1] & allowed[j][0]
    tab = Counter({anch[i]:1})
    def rec(j,n,t,left):
        if not n:
            if not any(t):
                yield tuple(sorted((m,v) for m,v in tab.items() if v))
            return
        if j == len(allowed) or any(t[x] and not (suffix_or[j]>>x&1)
                                    or t[x]!=n and suffix_and[j]>>x&1
                                    for x in range(len(t))):
            return
        m,c = allowed[j]
        bits = tuple((m>>x)&1 for x in range(len(t)))
        hi = min([n, left//c if c else n] + [v if bit else n-v for bit,v in zip(bits,t)])
        for k in range(hi+1):
            tab[m] += k
            yield from rec(j+1,n-k,tuple(v-k*bit for v,bit in zip(t,bits)),left-k*c)
            tab[m] -= k
    yield from rec(0,n,target,budget)

def check(p,g,tabs):
    s,z,b,d,a = p
    types = [(i,m,w) for i,tab in enumerate(tabs) for m,w in tab]
    T = len(types)
    w = [v for i,m,v in types]+[1]*len(g)
    adj = [0]*len(w)
    def edge(i,j):
        adj[i] |= 1<<j
        adj[j] |= 1<<i
    for u,(i,m,_) in enumerate(types):
        for v,(j,n,_) in enumerate(types[:u]):
            if (i-j)%5 in (1,4) and not (m & n):
                edge(u,v)
        for x in range(len(g)):
            if m>>x&1:
                edge(u,T+x)
    for x,gx in enumerate(g):
        for y in range(x):
            if gx>>y&1:
                edge(T+x,T+y)
    V = range(len(w))
    deg = [sum(w[j] for j in V if row>>j&1) for row in adj]
    if max(deg)>13 or any(deg[j]>13-d[i] for j,(i,m,_) in enumerate(types)):
        return
    e2 = sum(v*h for v,h in zip(w,deg))
    if e2<420:
        return
    for u in V:
        if w[u]>1 and not adj[u]:
            return
        for v in range(u):
            if adj[u]>>v&1:
                assert not (adj[u]&adj[v])
            elif not (adj[u]&adj[v]):
                return
    # Merge all identical open neighbourhoods, including exceptional twins.
    rep = list(dict.fromkeys(adj))
    W = [sum(w[j] for j in V if adj[j]==r) for r in rep]
    Q = nx.Graph()
    Q.add_nodes_from((i,{"w":v}) for i,v in enumerate(W))
    for i,r in enumerate(rep):
        for j in range(i):
            if r>>adj.index(rep[j])&1:
                Q.add_edge(i,j)
    alpha = max(sum(W[v] for v in c) for c in nx.find_cliques(nx.complement(Q)))
    if alpha <=13:
        assert sum(W)==33 and e2%2==0
        return Q,W,e2//2,alpha

buckets = defaultdict(list)
stats = Counter()
records = []
for ip,p,h,anch,q,g,masks,rows in rowcases():
    for rr in product(*rows):
        budget = q-sum(delta for delta,col in rr)
        if budget<0:
            continue
        cols = [col for delta,col in rr]
        s,z,b,d,a = p
        opts = [list(tables(i,a,b,anch,masks,cols,budget)) for i in range(5)]
        if not all(opts):
            continue
        stats[s,"margin systems"] += 1
        for tabs in product(*opts):
            stats[s,"tables"] += 1
            r = check(p,g,tabs)
            if r is None:
                continue
            stats[s,"valid"] += 1
            Q,W,e,alpha = r
            key = (e,alpha,tuple(sorted((W[v],Q.degree(v),sum(W[u] for u in Q[v])) for v in Q)))
            if any(nx.is_isomorphic(Q,H,node_match=lambda a,b:a["w"]==b["w"])
                   for H in buckets[key]):
                continue
            buckets[key].append(Q)
            stats[s,"new"] += 1
            records.append(dict(w=W,edges=sorted(list(x) for x in Q.edges()),e=e,alpha=alpha))
print("enumeration",sorted(stats.items()))
print("nonisomorphic graphs",len(records),"by (quotient size, red edges, alpha)",
      sorted(Counter((len(r["w"]),r["e"],r["alpha"]) for r in records).items()))
(wd/"graphs.json").write_text(json.dumps(records))
for i,r in enumerate(records[:12]):
    print(i,r)
```
