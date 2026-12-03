```python
import itertools as it
import math
from collections import Counter
from functools import cache, reduce
from operator import and_, or_
import networkx as nx

def edge(u,v):
    return min(u,v),max(u,v)

def seed(t):
    g=nx.cycle_graph(5)
    for a in (0,2,5,8)[:t]:
        x,y=g[a]
        b=len(g)
        g.remove_node(a)
        nx.add_path(g,(a,b,b+1,b+2))
        g.add_edges_from(it.product((x,y),(a,b+2)))
    return g

def pentagons(g):
    def dfs(p):
        if len(p)==5:
            if p[1]<p[-1] and g.has_edge(p[-1],p[0]):
                yield p
        else:
            for v in g[p[-1]]:
                if v>p[0] and v not in p:
                    yield from dfs(p+(v,))
    return sorted(f for u in g for f in dfs((u,)))

def getblocks():
    out=[]
    for t in range(1,5):
        g=seed(t)
        fs=pentagons(g)
        assert len(fs)==4*t
        pent=[frozenset(edge(v,f[i-1]) for i,v in enumerate(f)) for f in fs]
        hits=set()
        def branch(s):
            miss=next((p for p in pent if p.isdisjoint(s)),None)
            if miss is None:
                assert len(s)==t+1
                hits.add(tuple(sorted(s)))
            elif len(s)<t+1:
                for e in miss:
                    branch(s|{e})
        branch(set())
        for F in sorted(hits):
            h=g.copy()
            added={}
            for u,v in F:
                x=len(h)
                h.remove_edge(u,v)
                nx.add_path(h,(u,x,x+1,v))
                added[u,v]=(x,x+1)
                added[v,u]=(x+1,x)
            faces=[tuple(w for i,v in enumerate(f)
                         for w in (v,)+added.get((v,f[(i+1)%5]),())) for f in fs]
            assert all(len(f)==7 for f in faces)
            adj=[sum(1<<j for j in h[i]) for i in range(len(h))]
            @cache
            def alpha(s):
                if not s:
                    return 0
                b=s&-s
                r=s^b
                return max(alpha(r),1+alpha(r&~adj[b.bit_length()-1]))
            def gen(s,m):
                if not s:
                    yield m
                    return
                b=s&-s
                r=s^b
                q=r&~adj[b.bit_length()-1]
                if alpha(r)==alpha(s):
                    yield from gen(r,m)
                if 1+alpha(q)==alpha(s):
                    yield from gen(q,m|b)
            full=(1<<len(h))-1
            a=alpha(full)
            maxima=list(gen(full,0))
            alpha.cache_clear()
            assert 2*len(h)-5*a==-1
            allm=(1<<len(maxima))-1
            vm=[sum(1<<i for i,m in enumerate(maxima) if m>>v&1) for v in range(len(h))]
            tabs=[]
            for f in faces:
                tab={0:allm}
                for j,v in enumerate(f):
                    nxt={}
                    for s,m in tab.items():
                        take=m&vm[v]
                        if take:
                            nxt[s|(1<<j)]=take
                        if take!=m:
                            nxt[s]=m^take
                    tab=nxt
                tabs.append(tab)
            out.append((t,F,len(h),tuple(sorted(edge(u,v) for u,v in h.edges)),faces,a,tabs))
    return out

blocks=getblocks()
assert len(blocks)==160
assert any(F==((0,13),(2,16),(3,4),(5,6),(8,9)) for t,F,*_ in blocks)
P=[tuple((s+h*j)%7 for j in range(7)) for h in (1,-1) for s in range(7)]
move=[[sum(((m>>v)&1)<<j for j,v in enumerate(p)) for m in range(128)] for p in P]
def bits(x):
    while x:
        b=x&-x
        yield b.bit_length()-1
        x^=b
@cache
def orient(r,p):
    return sum(1<<move[p][s] for s in bits(r))
def minimal(d):
    ans={}
    for m in sorted(d,key=int.bit_count):
        if not any((old&m)==old for old in ans):
            ans[m]=d[m]
    return ans

def verify(ids,joins):
    uf=nx.utils.UnionFind()
    for i,bi in enumerate(ids):
        for v in range(blocks[bi][2]):
            uf[i,v]
    for i,fi,j,fj,p in joins:
        a,b=blocks[ids[i]][4][fi],blocks[ids[j]][4][fj]
        for k in range(7):
            uf.union((i,a[k]),(j,b[P[p][k]]))
    cls=sorted(sorted(c) for c in uf.to_sets())
    mp={x:k for k,c in enumerate(cls) for x in c}
    w=tuple(map(len,cls))
    g=nx.Graph()
    g.add_nodes_from(range(len(cls)))
    for i,bi in enumerate(ids):
        g.add_edges_from((mp[i,u],mp[i,v]) for u,v in blocks[bi][3])
    if nx.number_of_selfloops(g):
        return "loop"
    if not nx.check_planarity(g)[0]:
        return "nonplanar"
    og=math.inf
    for v in g:
        dist=nx.single_source_shortest_path_length(g,v)
        og=min(og,min((dist[x]+dist[y]+1 for x,y in g.edges if (dist[x]-dist[y])%2==0),
                      default=math.inf))
    if og<7:
        return "short odd cycle "+str(og)
    adj=[sum(1<<j for j in g[i]) for i in g]
    @cache
    def mw(s):
        if not s:
            return 0
        v=max(bits(s),key=lambda v:(s&adj[v]).bit_count())
        r=s^(1<<v)
        return max(mw(r),w[v]+mw(r&~adj[v]))
    M=mw((1<<len(g))-1)
    W=sum(w)
    assert M<sum(blocks[i][5] for i in ids) and 2*W>5*M
    print("CERTIFICATE: blocks (t,F), joins, quotient edges, preimage weights, planar, odd girth, W,M,2W-5M",
          [blocks[i][:2] for i in ids],joins,sorted(g.edges),w,True,og,W,M,2*W-5*M,flush=True)
    raise SystemExit

leaf={}
for bi,b in enumerate(blocks):
    for fi,tab in enumerate(b[6]):
        raw=sum(1<<m for m in tab)
        for p in range(14):
            leaf.setdefault(orient(raw,p),(bi,fi,p))
nleaf=14*sum(len(b[4]) for b in blocks)
leafmin=minimal(leaf)
U=reduce(and_,leaf)
assert U.bit_count()==7
print("oriented exposable leaf choices, distinct relations, inclusion-minimal relations:",
      nleaf,len(leaf),len(leafmin),flush=True)

half={}
halfcount=0
starcount,starbad,alldisk=Counter(),Counter(),Counter()
badexamples=Counter()
for ci,b in enumerate(blocks):
    tabs=b[6]
    allowed=[]
    cores=[]
    for tab in tabs:
        d={}
        for rel,rep in leafmin.items():
            mask=reduce(or_,(v for s,v in tab.items() if rel>>s&1),0)
            d.setdefault(mask,rep)
        d=minimal(d)
        allowed.append(d)
        cores.append(reduce(and_,d))
    alldisk[bool(reduce(and_,cores))]+=1
    for h in (2,3,4):
        for fs in it.combinations_with_replacement(range(len(tabs)),h-1):
            starcount[h]+=1
            if reduce(and_,(cores[f] for f in fs)):
                continue
            bad=next((ms for ms in it.product(*(allowed[f] for f in fs))
                      if not reduce(and_,ms)),None)
            if bad is not None:
                starbad[h]+=1
                if sum(badexamples.values())<50:
                    reps=[allowed[f][m] for f,m in zip(fs,bad)]
                    ids=[ci]+[bi for bi,_,_ in reps]
                    joins=[(0,f,i,fi,p) for i,(f,(_,fi,p)) in enumerate(zip(fs,reps),1)]
                    badexamples[verify(ids,joins)]+=1
    for out,tab in enumerate(tabs):
        for att,d in enumerate(allowed):
            halfcount+=nleaf
            for mask,rep in d.items():
                rel=sum(1<<s for s,v in tab.items() if v&mask)
                half.setdefault(rel,(ci,out,att,rep))

print("stars with any exposable faces (including repeated faces): h, "
      "root/multiset-of-faces, empty-match subsets, labeled leaf assignments",
      [(h,starcount[h],starbad[h],starcount[h]*nleaf**(h-1)) for h in (2,3,4)],flush=True)
print("central block admits one maximum compatible with every leaf on every face:",
      dict(alldisk),"first invalid witnesses, if any:",dict(badexamples),flush=True)
halfmin=minimal(half)
turned={}
for r,desc in halfmin.items():
    for p in range(14):
        turned.setdefault(orient(r,p),(desc,p))
turned=minimal(turned)
print("two-block halves, retained raw relations, minimal raw / oriented, "
      "minimum number of universal triplets supported:",
      halfcount,len(half),len(halfmin),len(turned),min((r&U).bit_count() for r in turned),flush=True)
least=128
empty=Counter()
for r,(c,o,a,lr) in halfmin.items():
    for s,((d,q,b,ls),p) in turned.items():
        least=min(least,(r&s).bit_count())
        if not r&s:
            i,j,pi=lr
            k,l,pk=ls
            empty[verify([c,i,d,k],[(0,a,1,j,pi),(0,o,2,q,p),(2,b,3,l,pk)])]+=1
print("ordered four-block paths, least number of jointly extendable middle signatures, "
      "incompatible minimal pairs:",14*halfcount**2,least,dict(empty))
```
