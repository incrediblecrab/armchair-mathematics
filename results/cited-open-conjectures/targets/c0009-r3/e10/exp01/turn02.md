```python
from itertools import combinations, combinations_with_replacement, permutations, product
from collections import Counter, defaultdict
from functools import lru_cache
import tempfile, os, json, time
import networkx as nx

outdir = tempfile.mkdtemp(prefix="p11-c3-census-")
print("census directory:", outdir, flush=True)
start = time.monotonic()

def profiles():
    seen = set()
    for d in list(product(range(2),repeat=5))+list(set(permutations((2,0,0,0,0)))):
        t = sum(d)
        for z in range(t//2+1):
            for loc in combinations_with_replacement(range(5),t-2*z):
                s = tuple(loc.count(i) for i in range(5))
                h = tuple(a+b for a,b in zip(d,s))
                w = tuple(5-sum(h)//2+h[(i+2)%5]+h[(i-2)%5] for i in range(5))
                if min(w)<1 or sum(a*b for a,b in zip(d,w))>10 or any(w[i]+w[(i+2)%5]>10 for i in range(5)):
                    continue
                key = min(tuple((d[(p+k*i)%5],s[(p+k*i)%5],w[(p+k*i)%5]) for i in range(5))
                          for p in range(5) for k in (-1,1))
                if (key,z) not in seen:
                    seen.add((key,z))
                    yield key,z

P = sorted(profiles(),key=lambda p:(sum(x[0] for x in p[0]),p))
assert len(P)==39
graphs = []
buckets = defaultdict(list)

def register(adj):
    n=len(adj)
    assert n==25 and all(not (a>>i&1) for i,a in enumerate(adj))
    for i,j in combinations(range(n),2):
        linked = adj[i]>>j&1
        assert linked==(adj[j]>>i&1)
        if linked == bool(adj[i]&adj[j]):
            return "not_maximal_or_triangle"
    groups = list(dict.fromkeys(adj))
    Q = nx.Graph()
    for i,a in enumerate(groups):
        Q.add_node(i,weight=adj.count(a),label=str(adj.count(a)))
    for i,j in combinations(range(len(groups)),2):
        if groups[i] >> adj.index(groups[j]) & 1:
            Q.add_edge(i,j)
    fp=nx.weisfeiler_lehman_graph_hash(Q,node_attr="label")
    for old in buckets[fp]:
        if nx.is_isomorphic(Q,old,node_match=lambda a,b:a["weight"]==b["weight"]):
            return "duplicate"
    if max(sum(Q.nodes[v]["weight"] for v in c) for c in nx.find_cliques(nx.complement(Q)))>10:
        return "alpha"
    buckets[fp].append(Q)
    graphs.append(tuple(adj))
    return "new"

@lru_cache(None)
def bin_options(w, anchor, totals, legal):
    r=len(totals)
    if anchor not in legal:
        return ()
    rem=tuple(k-(anchor>>x&1) for x,k in enumerate(totals))
    if any(k<0 or k>=w for k in rem):
        return ()
    ans=[]
    def visit(prefix,lo,rem,n):
        if n==0:
            ans.append((anchor,)+prefix)
            return
        for j in range(lo,len(legal)):
            m=legal[j]
            after=tuple(k-(m>>x&1) for x,k in enumerate(rem))
            if all(0<=k<n for k in after):
                visit(prefix+(m,),j,after,n-1)
    visit((),0,rem,w-1)
    return tuple(ans)

def census(key,z):
    d,s,w=zip(*key)
    loc=tuple(i for i in range(5) for _ in range(s[i]))+(-1,)*z
    r=len(loc)
    anchor=tuple(sum(1<<x for x in range(r) if loc[x]==i) for i in range(5))
    budget=10-sum(a*b for a,b in zip(d,w))
    pairs=list(combinations(range(r),2))
    stats=Counter()
    for em in range(1<<len(pairs)):
        X=[0]*r
        for j,(x,y) in enumerate(pairs):
            if em>>j&1:
                X[x]|=1<<y
                X[y]|=1<<x
        if any((X[x]&X[y]) for x,y in pairs if X[x]>>y&1):
            continue
        masks=tuple(m for m in range(1<<r) if not any((m>>x&1) and m&X[x] for x in range(r)))
        if any(m not in masks for m in anchor):
            continue
        allrows=[]
        for x in range(r):
            neigh=X[x]
            bounds=[]
            for i in range(5):
                if (anchor[(i-1)%5]|anchor[(i+1)%5])>>x&1:
                    bounds.append((0,))
                elif anchor[i]>>x&1:
                    bounds.append(range(1,w[i]+1))
                else:
                    bounds.append(range(w[i]))
            good=[]
            for row in product(*bounds):
                deficit=10-neigh.bit_count()-sum(row)
                if not 0<=deficit<=budget:
                    continue
                if any(not (anchor[i]>>x&1) and not (anchor[i]&neigh)
                       and row[(i-1)%5]+row[(i+1)%5]==0 for i in range(5)):
                    continue
                if not neigh and any(row[i]!=w[i] and row[(i-1)%5]+row[(i+1)%5]==0 for i in range(5)):
                    continue
                good.append((row,deficit))
            allrows.append(good)
        if any(not v for v in allrows):
            continue
        for pick in product(*allrows):
            rows=[p[0] for p in pick]
            excdef=sum(p[1] for p in pick)
            if excdef>budget:
                continue
            if any(any(rows[x][i]+rows[y][i]>w[i] for i in range(5)) for x,y in pairs if X[x]>>y&1):
                continue
            # Lower bound on absent consecutive-bin pairs, counted once.
            holes=sum(max((row[i]*row[(i+1)%5] for row in rows),default=0) for i in range(5))
            base=sum((d[i]+s[i])*w[i] for i in range(5))-sum(map(sum,rows))
            if base+2*holes+excdef>10:
                continue
            stats["row_tuples"]+=1
            opts=[]
            for i in range(5):
                l,h=(i-1)%5,(i+1)%5
                legal=[]
                for m in masks:
                    inside=[x for x in range(r) if m>>x&1]
                    if any(rows[x][i]==0 for x in inside):
                        continue
                    if any(not(m>>x&1) and rows[x][l]+rows[x][h]==0 and not (X[x]&m) for x in range(r)):
                        continue
                    minmiss=sum(max((rows[x][j] for x in inside),default=0) for j in (l,h))
                    maxmiss=sum(min(w[j],sum(rows[x][j] for x in inside)) for j in (l,h))
                    bd=d[i]+s[i]-len(inside)
                    if bd+minmiss>d[i]+budget-excdef or bd+maxmiss<d[i]:
                        continue
                    legal.append(m)
                options=bin_options(w[i],anchor[i],tuple(row[i] for row in rows),tuple(legal))
                if not options:
                    break
                opts.append(options)
            if len(opts)!=5:
                continue
            for bins in product(*opts):
                stats["multisets"]+=1
                ids=[(i,m) for i,ls in enumerate(bins) for m in ls]
                n=len(ids)
                adj=[0]*25
                def link(i,j):
                    adj[i]|=1<<j
                    adj[j]|=1<<i
                for i,(g,m) in enumerate(ids):
                    for j in range(i):
                        h,b=ids[j]
                        if (g-h)%5 in (1,4) and not (m&b):
                            link(i,j)
                    for x in range(r):
                        if m>>x&1:
                            link(i,n+x)
                for x,y in pairs:
                    if X[x]>>y&1:
                        link(n+x,n+y)
                ds=[10-a.bit_count() for a in adj]
                if min(ds)<0 or sum(ds)>10 or any(ds[i]<d[g] for i,(g,m) in enumerate(ids)):
                    continue
                stats[register(adj)]+=1
    return stats

grand=Counter()
for j,(key,z) in enumerate(P):
    result=census(key,z)
    grand.update(result)
    with open(os.path.join(outdir,"graphs.json"),"w") as f:
        json.dump(graphs,f)
    print(j+1,"profile",key,"z",z,"counts",dict(result),"elapsed",round(time.monotonic()-start,1),flush=True)
print("totals",dict(grand))
print("isomorphism classes by edges and twin quotient order:",
      sorted(Counter((sum(a.bit_count() for a in G)//2,len(set(G))) for G in graphs).items()))
```
