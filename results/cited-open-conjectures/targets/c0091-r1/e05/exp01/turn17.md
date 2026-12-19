```python
import itertools as I
from collections import Counter, defaultdict, deque
import networkx as nx
from pysat.solvers import Solver

def canon(t):
    d={}
    return tuple(d.setdefault(a,len(d)) for a in t)

pairs=list(I.permutations(range(4),2))
P=sorted({canon((a,b,x,y)) for a,x in pairs for b,y in pairs})
def expansion(p):
    a,b,u,v=p
    return frozenset(canon((a,b,x,y)) for x in set(range(4))-{a,u}
                     for y in set(range(4))-{b,v})
def satclauses(g,q,ports=()):
    g=g.copy();n=len(g)
    for j,u in enumerate(ports):g.add_edge(u,n+j)
    X=lambda v,a:1+q*v+a
    C=[];bad=[t for t in I.product(range(q),repeat=3) if len(set(t))!=2]
    for v in g:
        C.append([X(v,a) for a in range(q)])
        C.extend([-X(v,a),-X(v,b)] for a,b in I.combinations(range(q),2))
        if v<n:
            assert len(g[v])==3
            C.extend([-X(u,a) for u,a in zip(g[v],t)] for t in bad)
    for u,v in g.edges():
        C.extend([-X(u,a),-X(v,a)] for a in range(q))
    return C
def tab2(name):
    g=nx.from_graph6_bytes(name.encode());n=len(g)
    with Solver(name='g4',bootstrap_with=satclauses(g,4,[n-2,n-1])) as s:
        return frozenset(p for p in P if s.solve(assumptions=[1+4*(n-2+j)+a for j,a in enumerate(p)]))
small=[tab2(s) for s in ('C}','E}GW','E{So','GxoW_K')]
def graft(old,t):
    # old is a literal set of (own,external) pairs at one terminal while
    # one fixed internal colouring is in force at all four old terminals.
    return frozenset((y,b) for y,b in pairs
                     if any(canon((x,y,a,b)) in t for a,x in old))
base=frozenset({(0,2),(0,3)}) # own=0, extra forbidden=1
seen={base:()};todo=deque([base])
while todo:
    k=todo.popleft()
    for j,t in enumerate(small):
        r=graft(k,t)
        if r not in seen:
            seen[r]=seen[k]+(j,);todo.append(r)
print("literal single-port behaviours via previously certified decorations",len(seen))
for p in P:
    target=graft(base,expansion(p))
    paths=[v for u,v in seen.items() if u<=target]
    print("primitive two-port forbidden template",p,"expands to",sorted(expansion(p)),
          "effective pairs",len(target),"known chain dominated",min(paths,key=len) if paths else None)
print("inclusion-minimal effective behaviours for arbitrary locally four-feasible two-pole",
      [sorted(u) for u in set(graft(base,expansion(p)) for p in P)
       if not any(graft(base,expansion(q))<u for q in P)])

# Account for every open-four-empty two-pole in the bounded decoration census.
def twofrags():
    layer=[((0,1),)*3,((0,0),(0,1),(1,1))]
    for n in range(2,11,2):
        new=[];buckets=defaultdict(list)
        def add(E):
            E=tuple(sorted(tuple(sorted(e)) for e in E));G=nx.Graph()
            for e,m in Counter(E).items():G.add_edge(*e,m=str(m))
            k=nx.weisfeiler_lehman_graph_hash(G,edge_attr='m')
            if any(nx.is_isomorphic(G,H,edge_match=lambda a,b:a['m']==b['m']) for H in buckets[k]):return
            new.append(E);buckets[k].append(G)
        for E in layer:
            B=sorted(set(E));G=nx.Graph()
            for e,m in Counter(E).items():G.add_edge(*e,m=m)
            perms={tuple(B.index(tuple(sorted((p[a],p[b])))) for a,b in B)
                   for p in nx.algorithms.isomorphism.GraphMatcher(
                       G,G,edge_match=lambda a,b:a['m']==b['m']).isomorphisms_iter()}
            seen=set()
            for sub in I.combinations_with_replacement(range(len(E)),2):
                counts=Counter(sub);groups=defaultdict(list)
                for i,e in enumerate(E):groups[e].append(counts[i])
                key=tuple(tuple(sorted(groups[e])) for e in B)
                if key in seen or any((a==b and min(L)<2) or L.count(0)>1 for (a,b),L in zip(B,key)):continue
                seen.update(tuple(key[i] for i in p) for p in perms)
                g=nx.Graph();v=n
                for (a,b),L in zip(B,key):
                    for k in L:
                        path=[a,*range(v,v+k),b]
                        g.add_edges_from(zip(path,path[1:]));v+=k
                assert v==n+2 and len(g)==v
                yield n+2,g
            if n==10:continue
            for i,(a,b) in enumerate(E):
                R=E[:i]+E[i+1:]
                add(R+((a,n),(n,b),(n,n+1),(n+1,n+1)))
                add(R+((a,n),(n,n+1),(n,n+1),(n+1,b)))
                for j in range(i+1,len(E)):
                    c,d=E[j]
                    add(E[:i]+E[i+1:j]+E[j+1:]+((a,n),(n,b),(c,n+1),(n+1,d),(n,n+1)))
        layer=new
res=Counter()
for n,g in twofrags():
    with Solver(name='g4',bootstrap_with=satclauses(g,4,(n-2,n-1))) as s:
        ok=s.solve()
    other=None
    if not ok:
        # Enumerate colour partitions of internal vertices; exterior colours
        # can always be chosen freely for a degree-two terminal afterwards.
        c=[-1]*n
        def rec(i,used):
            if i==n:return True
            for a in range(used+1):
                if any(c[u]==a for u in g[i]):continue
                c[i]=a
                if all(len(g[u])!=3 or any(c[v]<0 for v in g[u]) or len({c[v] for v in g[u]})==2 for u in g[i]):
                    if rec(i+1,max(used,a+1)):return True
                c[i]=-1
            return False
        other=rec(0,0)
    res[n,ok,other]+=1
print("two-port census by order, four feasible, unrestricted if four-empty",sorted(res.items()),flush=True)

# Positive control: can the smallest mono-terminal K5 planting actually
# require four, and how many sites must split their four terminal colours?
for name in ('G`qa`_','GQr@`_','GKqa`_'):
    f=nx.from_graph6_bytes(name.encode());n=len(f);assert n==8
    for twist in range(12):
        G=nx.Graph();pt=[]
        for i in range(5):
            G.add_nodes_from(range(i*n,(i+1)*n))
            G.add_edges_from((i*n+a,i*n+b) for a,b in f.edges())
            r=list(I.permutations(range(4)))[(twist*(1+i*i))%24]
            pt.append(dict(zip([j for j in range(5) if j!=i],[i*n+n-4+v for v in r])))
        for i,j in I.combinations(range(5),2):G.add_edge(pt[i][j],pt[j][i])
        assert nx.is_connected(G) and all(d==3 for _,d in G.degree())
        def solve(q,units=(),forcedmono=()):
            C=satclauses(G,q);X=lambda v,a:1+q*v+a
            C.extend([[X(u,a)] for u,a in units])
            for i in forcedmono:
                vs=list(pt[i].values())
                for v in vs[1:]:
                    C.extend([-X(vs[0],a),X(v,a)] for a in range(q))
            with Solver(name='g4',bootstrap_with=C) as s:
                if not s.solve():return
                m=set(s.get_model())
            c=[next(a for a in range(q) if X(u,a) in m) for u in range(len(G))]
            assert all(c[u]!=c[v] for u,v in G.edges())
            assert all(len({c[u] for u in G[v]})==2 for v in G)
            return c
        five=solve(5,[(v,i) for i in range(5) for v in pt[i].values()])
        assert five is not None
        if solve(3) is not None:continue
        for split in range(6):
            four=None
            for mono in I.combinations(range(5),5-split):
                four=solve(4,forcedmono=mono)
                if four is not None:break
            if four is not None:break
        assert four is not None
        print("explicit sharp control: fragment, twist, internal edges, port vertices in neighbour order",
              name,twist,sorted(f.edges()),[[v-i*n for v in d.values()] for i,d in enumerate(pt)],
              "minimum split sites with four colours",split,flush=True)
        print("five witness"," ".join(''.join(map(str,five[i*n:(i+1)*n])) for i in range(5)),
              "four witness"," ".join(''.join(map(str,four[i*n:(i+1)*n])) for i in range(5)),flush=True)
        break
    else:
        print("no three-infeasible positive control amongst 12 port orders for",name)
```

