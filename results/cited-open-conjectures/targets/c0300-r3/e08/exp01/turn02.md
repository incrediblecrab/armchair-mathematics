```python
import base64, itertools as it, json, time, warnings, zlib
from collections import Counter, defaultdict, deque
from functools import lru_cache
import networkx as nx

warnings.filterwarnings("ignore", message="The hashes produced")
t0 = time.monotonic()
target = {8:1, 16:6, 24:16, 32:84}
old = """c-p;G!A`?44E>cUXD$qc5SM4iAcHDoq#brZQ`o5-kPv6YzhkFjjM5EQH>xyo?D+ZhCFyHAPZyK>q)!iIZCV^n((zgK*rRB31tVgAh%hr=CXd_8ZAN2I0wcqFL;e!DTMq=}^t3|G9a4p$c%}k_zzQ?eM{jPRa5ym|pyj}vS6-;aIQxo>3hf^F!sy)-*0m40pMuO|Q{?BA9x?fS71>rLlslPL<;qIALXlC>z$J9cn-!>n!xF?Au5Z}ks}s-AZblXrT4+!zACyoop)3)-0oJtgZ;N!Vw_+Dyoe_Z=>1H+7e8+{*fpCZT@@U*49Rh6mkGL{Y-~Hfj;Y$a?-ON{a(Raf+lRfU6{6UAIUt|xL2G6e?<i6SHd;F<`?aa68E2H&YyuAZYg2kr"""
old = json.loads(zlib.decompress(base64.b85decode(old)))
cat = {}
def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b
def adj(g):
    return tuple(sum(1<<v for v in g[u]) for u in range(len(g)))
def graph(a):
    g = nx.empty_graph(len(a))
    g.add_edges_from((u,v) for u,row in enumerate(a) for v in bits(row) if v>u)
    return g
def solver(a):
    @lru_cache(None)
    def f(s):
        if not s: return 0
        v = min(bits(s), key=lambda x:(s&a[x]).bit_count())
        N = s&a[v]
        t = s ^ (1<<v)
        take = 1+f(t&~N)
        if N.bit_count()<=1: return take
        if N.bit_count()==2:
            x,y = bits(N)
            if a[x]>>y&1: return take
            return max(take,2+f(t&~(N|a[x]|a[y])))
        return max(take,f(t))
    return f
def sized(a,f,s,k):
    if k==0:
        yield 0
    elif s and f(s)>=k:
        b=s&-s; t=s^b
        yield from sized(a,f,t,k)
        for z in sized(a,f,t&~a[b.bit_length()-1],k-1):
            yield z|b
def fresh(g,bins):
    key=(len(g),g.number_of_edges(),nx.weisfeiler_lehman_graph_hash(g,iterations=5))
    if any(nx.is_isomorphic(g,h) for h in bins[key]): return False
    bins[key].append(g)
    return True
def code(g):
    return nx.to_graph6_bytes(g,header=False).strip().decode()
def snap():
    raw=json.dumps({n:[code(g) for g in gs] for n,gs in cat.items()}).encode()
    return base64.b85encode(zlib.compress(raw,9)).decode()
def edge_reps(g):
    left={tuple(sorted(e)) for e in g.edges}
    autos=list(nx.isomorphism.GraphMatcher(g,g).isomorphisms_iter())
    out=[]
    while left:
        u,v=min(left)
        out.append((u,v))
        left-={tuple(sorted((p[u],p[v]))) for p in autos}
    return out

for n,end in [(8,12),(16,45),(24,110),(32,267)]:
    k=3*n//8
    gs=cat[n]=[]
    gb=defaultdict(list); rb=defaultdict(list); q=deque()
    seen=set(); rawroots=set(); stats=Counter()
    def insert(g,src,known=False):
        if len(gs)>=target[n]: return
        a=adj(g)
        if a in seen: return
        seen.add(a)
        if not all(2<=row.bit_count()<=3 for row in a): return
        if any(a[u]&a[v] for u,v in g.edges): return
        if not nx.is_connected(g): return
        if not known and solver(a)((1<<n)-1)!=k: return
        if not nx.check_planarity(g)[0] or not fresh(g,gb): return
        gs.append(g); q.append(g); stats[src]+=1
    for s in old[str(n)]:
        insert(nx.from_graph6_bytes(s.encode()),'previous')
    for h in range(8,n//2+1,8):
        if len(gs)>=target[n]: break
        for i,A in enumerate(cat[h]):
            if len(gs)>=target[n]: break
            for j,B in enumerate(cat[n-h]):
                if len(gs)>=target[n]: break
                if h==n-h and j<i: continue
                G=nx.disjoint_union(A,B)
                for u,v in it.product([u for u in A if A.degree(u)==2],
                                      [h+v for v in B if B.degree(v)==2]):
                    g=G.copy(); g.add_edge(u,v); insert(g,'bridge',True)
                for (u,v),(x,y) in it.product(edge_reps(A),edge_reps(B)):
                    x+=h; y+=h
                    for l,r in [(x,y),(y,x)]:
                        g=G.copy()
                        g.remove_edges_from([(u,v),(x,y)])
                        g.add_edges_from([(u,l),(v,r)])
                        insert(g,'two-edge sum')
    while q and len(gs)<target[n] and time.monotonic()-t0<end:
        G=q.popleft()
        for u,v in it.combinations([u for u in G if G.degree(u)==2],2):
            if not G.has_edge(u,v):
                g=G.copy(); g.add_edge(u,v); insert(g,'add')
        for u,v in G.edges:
            if min(G.degree(u),G.degree(v))==3:
                g=G.copy(); g.remove_edge(u,v); insert(g,'delete')
        for v in sorted(G,key=G.degree):
            if len(gs)>=target[n] or time.monotonic()-t0>end: break
            d=G.degree(v)
            rem=set(G)-{v}-set(G[v])
            R=nx.convert_node_labels_to_integers(G.subgraph(rem),ordering="sorted")
            a=adj(R); m=len(a); allv=(1<<m)-1
            if a in rawroots: continue
            rawroots.add(a)
            if not fresh(R,rb): continue
            stats['roots']+=1
            f=solver(a)
            assert f(allv)==k-1
            levels=[list(sized(a,f,allv,k-i)) for i in range(1,d)]
            ports=[u for u in R if R.degree(u)<3]
            need1=sum(1<<u for u in ports if R.degree(u)<2)
            need2=sum(1<<u for u in ports if R.degree(u)==0)
            cap1=sum(1<<u for u in ports if R.degree(u)==2)
            cap2=sum(1<<u for u in ports if R.degree(u)==1)
            opts=[(u,) for u in ports]+[(u,w) for u,w in it.combinations(ports,2) if not R.has_edge(u,w)]
            masks=[sum(1<<u for u in opt) for opt in opts]
            E=[[sum(1<<i for i,s in enumerate(sets) if not s&C) for C in masks] for sets in levels]
            def extend(ids):
                U=D=T=0
                for i in ids:
                    M=masks[i]; T|=D&M; D|=U&M; U|=M
                if (D&cap1) or (T&cap2) or (need1&~U) or (need2&~D): return
                g=R.copy(); g.add_nodes_from(range(m,n))
                for j,i in enumerate(ids):
                    g.add_edge(n-1,m+j)
                    g.add_edges_from((m+j,u) for u in opts[i])
                insert(g,'claw replacement',True)
            for i,M in enumerate(masks):
                for j in range(i,len(masks)):
                    if M&masks[j]&cap1 or E[0][i]&E[0][j]: continue
                    if d==2:
                        extend((i,j))
                    else:
                        bad=E[1][i]&E[1][j]
                        for l in range(j,len(masks)):
                            if (E[0][i]|E[0][j])&E[0][l] or bad&E[1][l]: continue
                            extend((i,j,l))
    assert all(solver(adj(g))((1<<n)-1)==k for g in gs)
    print(n,len(gs),sorted(Counter(g.number_of_edges() for g in gs).items()),dict(stats),
          "time",round(time.monotonic()-t0,1),flush=True)
print("CATALOG",snap(),flush=True)
```
