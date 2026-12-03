```python
import itertools as it
import time
from collections import Counter, deque
from functools import cache, lru_cache
import networkx as nx

# Two blocks, TWO independently aligned interfaces, arbitrary subsets on both.
# Use all maximum sets, not just those attaining three vertices on each rim.
start = time.monotonic()
D = [tuple((a+s*x)%7 for x in range(7)) for s in (1,-1) for a in range(7)]
I = [m for m in range(128) if all(not (m>>j & m>>((j+1)%7) & 1) for j in range(7))]
index = {m:i for i,m in enumerate(I)}
assert len(I)==29
move = [[index[sum(((m>>v)&1)<<i for i,v in enumerate(p))] for m in I] for p in D]
back = [[r.index(i) for i in range(29)] for r in move]
inv = [[p.index(i) for i in range(7)] for p in D]

def bits(m):
    while m:
        x=m&-m
        yield x.bit_length()-1
        m^=x

@cache
def col(m,p):
    return sum(1<<move[p][i] for i in bits(m))

def allmax(g):
    adj=[sum(1<<j for j in g[i]) for i in range(len(g))]
    @cache
    def a(s):
        if not s:
            return 0
        b=s&-s
        r=s^b
        return max(a(r),1+a(r&~adj[b.bit_length()-1]))
    def gen(s,m):
        if not s:
            yield m
            return
        b=s&-s
        r=s^b
        q=r&~adj[b.bit_length()-1]
        if a(r)==a(s):
            yield from gen(r,m)
        if 1+a(q)==a(s):
            yield from gen(q,m|b)
    n=(1<<len(g))-1
    ans=a(n),tuple(gen(n,0))
    a.cache_clear()
    return ans

blocks=[]
raw={}
g=nx.cycle_graph(5)
for t,a in enumerate((0,2,5,8),1):
    x,y=g[a]
    n=len(g)
    g.remove_node(a)
    nx.add_path(g,(a,n,n+1,n+2))
    g.add_edges_from(it.product((x,y),(a,n+2)))
    def pent(p):
        if len(p)==5:
            if p[0] in g[p[-1]] and p[1]<p[-1]:
                yield p
        else:
            for v in g[p[-1]]:
                if v>p[0] and v not in p:
                    yield from pent(p+(v,))
    fs=sorted(f for u in g for f in pent((u,)))
    pentedges=[frozenset(tuple(sorted((v,f[j-1]))) for j,v in enumerate(f)) for f in fs]
    hits=set()
    def hit(s):
        f=next((f for f in pentedges if f.isdisjoint(s)), None)
        if f is None:
            assert len(s)==t+1
            hits.add(tuple(sorted(s)))
        elif len(s)<=t:
            for e in f:
                hit(s|{e})
    hit(set())
    for F in sorted(hits):
        h=g.copy()
        added={}
        for u,v in F:
            n=len(h)
            h.remove_edge(u,v)
            nx.add_path(h,(u,n,n+1,v))
            added[u,v],added[v,u]=(n,n+1),(n+1,n)
        faces=[tuple(w for j,v in enumerate(f) for w in (v,)+added.get((v,f[(j+1)%5]),()))
               for f in fs]
        alpha,ms=allmax(h)
        assert 2*len(h)-5*alpha==-1
        bi=len(blocks)
        blocks.append((t,F,h,faces,alpha))
        vm=[sum(1<<j for j,m in enumerate(ms) if m>>v&1) for v in h]
        # Vertex insertion order is not numerical after replacements.
        vm=dict(zip(h,vm))
        tabs=[]
        for f in faces:
            tab={0:(1<<len(ms))-1}
            for j,v in enumerate(f):
                nxt={}
                for s,m in tab.items():
                    z=m&vm[v]
                    if z:
                        nxt[s|(1<<j)]=z
                    if m!=z:
                        nxt[s]=m^z
                tab=nxt
            tabs.append({index[s]:m for s,m in tab.items()})
        for i,j in it.product(range(len(faces)),repeat=2):
            f,e=faces[i],faces[j]
            ov=tuple(e.index(v) if v in e else -1 for v in f)
            rows=[0]*29
            for u,m in tabs[i].items():
                rows[u]=sum(1<<v for v,n in tabs[j].items() if m&n)
            raw.setdefault((tuple(rows),ov),(bi,i,j))
assert len(blocks)==160

# The overlap vector is retained as well as the entire 29-by-29 table.
# Thus symmetry reduction cannot discard an inequivalent rim equality.
seen=set()
classes=[]
for (r,ov),(bi,i,j) in raw.items():
    if (r,ov) in seen:
        continue
    orbit={}
    for q in range(14):
        cr=tuple(col(m,q) for m in r)
        oq=tuple(inv[q][k] if k>=0 else -1 for k in ov)
        for p in range(14):
            z=(tuple(cr[k] for k in back[p]),tuple(oq[k] for k in D[p]))
            orbit.setdefault(z,(bi,i,j,p,q))
    seen.update(orbit)
    classes.append(((r,ov),(bi,i,j,0,0),orbit))
print("ordered rim pairs including repeated rims; raw profiles, symmetry classes, "
      "oriented profiles:",len(raw),len(classes),len(seen),flush=True)

# Forbid pairs of contacts that violate injectivity or create a short odd
# closed walk using only known rim edges. Both are necessary tests.
@cache
def geometry(ov):
    ids=list(range(14))
    for i,j in enumerate(ov):
        if j>=0:
            ids[7+j]=i
    adj=[set() for _ in ids]
    for v in range(14):
        a,b=ids[v],ids[7*(v//7)+(v+1)%7]
        adj[a].add(b)
        adj[b].add(a)
    d=[]
    for s in ids:
        ds={(s,0):0}
        qu=deque(ds)
        while qu:
            v,p=qu.popleft()
            if ds[v,p]==5:
                continue
            for w in adj[v]:
                if (w,1-p) not in ds:
                    ds[w,1-p]=ds[v,p]+1
                    qu.append((w,1-p))
        d.append([(ds.get((v,0),99),ds.get((v,1),99)) for v in ids])
    return ids,d

@cache
def conflicts(oa,ob):
    a,d=geometry(oa)
    b,e=geometry(ob)
    return tuple((1<<i,1<<j) for i,j in it.combinations(range(14),2)
                 if (a[i]==a[j])!=(b[i]==b[j])
                 or min(d[i][j][0]+e[i][j][1],d[i][j][1]+e[i][j][0])<7)

@cache
def projected_cols(r,m):
    return sum(1<<v for v in {index[I[i]&m] for i in bits(r)})

@lru_cache(maxsize=24000)
def project(r,s):
    a,b=s&127,s>>7
    z=[0]*29
    for i,x in enumerate(r):
        if x:
            z[index[I[i]&a]] |= projected_cols(x,b)
    return tuple(z)

def meet(a,b):
    return any(x&y for x,y in zip(a,b))

def oddg(g):
    best=999
    for u in g:
        ds=nx.single_source_shortest_path_length(g,u)
        for v,w in g.edges:
            if v in ds and w in ds and ds[v]%2==ds[w]%2:
                best=min(best,ds[v]+ds[w]+1)
    return best

@lru_cache(maxsize=24000)
def rimshort(oa,ob,s):
    a,_=geometry(oa)
    b,_=geometry(ob)
    uf=nx.utils.UnionFind()
    for i in bits(s):
        uf.union(a[i],14+b[i])
    h=nx.Graph()
    for v in range(14):
        w=7*(v//7)+(v+1)%7
        h.add_edge(uf[a[v]],uf[a[w]])
        h.add_edge(uf[14+b[v]],uf[14+b[w]])
    return oddg(h)<7

def verify(da,db,s):
    def ports(desc):
        bi,i,j,p,q=desc
        fs=blocks[bi][3]
        return tuple(fs[i][v] for v in D[p])+tuple(fs[j][v] for v in D[q])
    a,b=ports(da),ports(db)
    ba,bb=blocks[da[0]],blocks[db[0]]
    ga,gb=ba[2],bb[2]
    mp={b[k]:a[k] for k in bits(s)}
    assert len(mp)==len(set(mp.values()))
    q=ga.copy()
    w=[1]*len(q)
    for u in gb:
        if u in mp:
            w[mp[u]]+=1
        else:
            mp[u]=len(w)
            w.append(1)
    q.add_edges_from((mp[u],mp[v]) for u,v in gb.edges)
    assert not nx.number_of_selfloops(q)
    og=oddg(q)
    pl=nx.check_planarity(q)[0]
    if og<7 or not pl:
        return ("short-odd" if og<7 else "nonplanar",og)
    adj=[sum(1<<v for v in q[u]) for u in range(len(q))]
    @cache
    def mw(s):
        if not s:
            return 0
        v=max(bits(s),key=lambda j:(adj[j]&s).bit_count())
        r=s^(1<<v)
        return max(mw(r),w[v]+mw(r&~adj[v]))
    W,M=sum(w),mw((1<<len(q))-1)
    assert M<ba[4]+bb[4] and 2*W>5*M
    print("CERTIFICATE: blocks, contact pairs, quotient edges, preimage weights, "
          "simple, planar, odd girth, W,M,2W-5M:",
          ba[:2],bb[:2],[(a[k],b[k]) for k in bits(s)],sorted(q.edges),
          w,True,pl,og,W,M,2*W-5*M,flush=True)
    raise SystemExit

count=Counter()
reasons=Counter()
full=(1<<14)-1

def search(ra,oa,rb,ob):
    con=conflicts(oa,ob)
    @cache
    def walk(s):
        if s!=full and meet(project(ra,s),project(rb,s)):
            return None
        for a,b in con:
            if s&a and s&b:
                for x in (a,b):
                    z=walk(s^x)
                    if z is not None:
                        return z
                return None
        if not rimshort(oa,ob,s):
            return s
        # A short odd walk persists on adding more equalities. Extract one
        # inclusion-minimal forbidden contact set, and branch soundly on it.
        cut=s
        for j in bits(s):
            if rimshort(oa,ob,cut^(1<<j)):
                cut^=1<<j
        assert cut
        for j in bits(cut):
            z=walk(s^(1<<j))
            if z is not None:
                return z
        return None
    z=walk(full)
    walk.cache_clear()
    return z

complete=True
for ai,((ra,oa),da,_) in enumerate(classes):
    for (_,_,orb) in classes[:ai+1]:
        for (rb,ob),db in orb.items():
            count["alignment profiles"]+=1
            if meet(ra,rb):
                count["full match"]+=1
                continue
            s=search(ra,oa,rb,ob)
            if s is None:
                count["all admissible partials match despite empty full match"]+=1
            else:
                count["unresolved by rim geometry"]+=1
                outcome=verify(da,db,s)
                reasons[outcome]+=1
                if sum(reasons.values())<=3:
                    print("empty actual-max match surviving rim-only cuts, example blocks, "
                          "ports, contact mask, full-graph rejection:",
                          blocks[da[0]][:2],da[1:],blocks[db[0]][:2],db[1:],s,outcome,flush=True)
        if time.monotonic()-start>245:
            complete=False
            break
    if not complete:
        break
print("complete, last left class, profile counts, first unresolved representative per "
      "alignment, elapsed:",complete,ai,dict(count),dict(reasons),round(time.monotonic()-start,1))
```
