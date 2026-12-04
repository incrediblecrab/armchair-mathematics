```python
from collections import Counter
from itertools import combinations, product
from random import Random
import hashlib
import networkx as nx
from pysat.solvers import Minisat22

rng = Random(140501)
pairs = list(combinations(range(4),2))
def norm(t):
    d = {}
    return tuple(d.setdefault(x,len(d)) for x in t)
T = sorted({norm(t) for t in product(range(4),repeat=5)
            if all(t[i]!=t[i-1] for i in range(5))})
assert len(T)==10

def barrel(k):
    G = nx.Graph()
    for i in range(k):
        a,b,j=1+i,1+k+i,(i+1)%k
        G.add_edges_from([(0,a),(a,1+j),(b,1+k+j),(2*k+1,b),(a,b),(1+j,b)])
    return G

def faces(G):
    ok,E=nx.check_planarity(G)
    assert ok
    seen=set()
    F=[tuple(E.traverse_face(u,v,seen)) for u in E for v in E[u] if (u,v) not in seen]
    assert all(len(f)==3 for f in F)
    return F,E

def goldberg():
    G=barrel(5)
    F,_=faces(G)
    edges=sorted(tuple(sorted(e)) for e in G.edges())
    mids={e:12+i for i,e in enumerate(edges)}
    H=nx.Graph()
    for (u,v),m in mids.items():
        H.add_edges_from([(u,m),(v,m)])
    for f in F:
        ms=[mids[tuple(sorted(e))] for e in combinations(f,2)]
        H.add_edges_from(combinations(ms,2))
    return H

def mutate(G,steps):
    for _ in range(steps):
        flips, shrinks=[],[]
        for u,v in sorted(tuple(sorted(e)) for e in G.edges()):
            com=sorted(set(G[u]) & set(G[v]))
            if len(com)!=2: continue
            a,b=com
            if min(G.degree(u),G.degree(v))>=6 and not G.has_edge(a,b):
                flips.append((u,v,a,b))
            if min(G.degree(a),G.degree(b))>=6:
                shrinks.append((u,v))
        if shrinks and len(G)>14 and (not flips or rng.random()<0.27):
            u,v=rng.choice(shrinks)
            G.add_edges_from([(u,w) for w in G[v] if w!=u])
            G.remove_node(v)
        elif flips:
            u,v,a,b=rng.choice(flips)
            G.remove_edge(u,v)
            G.add_edge(a,b)
        else:
            break
    return nx.relabel_nodes(G,{u:i for i,u in enumerate(sorted(G))})

def idx(v,c):
    return 4*v+c+1
def test(G,I,O,marks,universal,indices):
    cnf=[]
    for v in G:
        cnf.append([idx(v,c) for c in range(4)])
        cnf.extend([-idx(v,c),-idx(v,d)] for c,d in pairs)
    if universal:
        diff=G.edges
        required=set(G)-set(I)
    else:
        diff={tuple(sorted(e)) for f in marks for e in combinations(f,2)}
        diff.update(tuple(sorted((v,I[j-1]))) for j,v in enumerate(I))
        required=set(G)-set(I)-{v for f in marks for v in f}
    for u,v in diff:
        cnf.extend([-idx(u,c),-idx(v,c)] for c in range(4))
    for v in required:
        assert len(G[v])>=3
        cnf.extend([idx(w,c) for w in G[v] for c in p] for p in pairs)
    out=0
    with Minisat22(bootstrap_with=cnf) as sat:
        for j in indices:
            if sat.solve(assumptions=[idx(v,c) for v,c in zip(O,T[j])]):
                out|=1<<j
    return out

univ=Counter()
exact=Counter()
worst={}
sample={}
order_hist=Counter()
records=[]
D=goldberg()
for trial in range(420):
    H=D.copy() if trial%3==0 else barrel(rng.randrange(7,15))
    H=mutate(H,rng.randrange(4,38))
    if nx.node_connectivity(H)!=5: continue
    code=nx.to_graph6_bytes(H,nodes=sorted(H),header=False).strip().decode()
    # Serialize and immediately reload so all published holes use graph6 labels.
    if code in sample: continue
    H=nx.from_graph6_bytes(code.encode())
    F,E=faces(H)
    assert min(dict(H.degree()).values())==5 and len(H.edges)==3*len(H)-6
    R={}
    for v in H:
        if H.degree(v)==5:
            arr=list(E.neighbors_cw_order(v))
            R[v]=min(tuple(arr[(j+s*i)%5] for i in range(5))
                     for j in range(5) for s in (-1,1))
    L=[(u,v) for u in R for v in R if nx.shortest_path_length(H,u,v)>=3]
    if not L: continue
    sample[code]=True
    order_hist[len(H)]+=1
    choices=[(-1,rng.choice(sorted(R)))]+rng.sample(L,min(2,len(L)))
    for i,o in choices:
        tag='seed' if i<0 else 'layer'
        I,O=R.get(i,()),R[o]
        G=H.subgraph(set(H)-{i,o}).copy()
        ff=[f for f in F if i not in f and o not in f]
        U=test(G,I,O,(),True,range(10))
        univ[tag,U.bit_count()]+=1
        pending=[j for j in range(10) if not U>>j&1]
        marks={frozenset():-1}
        for m in range(32):
            P={O[j] for j in range(5) if m>>j&1}
            marks.setdefault(frozenset(f for f in ff if P.isdisjoint(f)),m)
        for M,m in marks.items():
            B=U|(test(G,I,O,M,False,pending) if pending else 0)
            exact[tag,B.bit_count()]+=1
            r=(B.bit_count(),len(H),code,i,o,m,B,I,O)
            if tag not in worst or r<worst[tag]: worst[tag]=r
            if B!=1023: records.append((tag,r))
    if len(sample)>=200: break

print("Parents:",len(sample),"orders:",sorted(order_hist.items()),
      "digest of newline-separated graph6 in visit order:",
      hashlib.sha256('\n'.join(sample).encode()).hexdigest())
print("Universal proper witnesses: (piece, # saturated proper output orbits) -> pieces:",
      sorted(univ.items()))
print("Exact protected-mask tests, same key -> markings:",sorted(exact.items()))
print("Rim orbit order:",[''.join(map(str,t)) for t in T])
print("Min records (#orbits,n,graph6,in-hole,out-hole,mask,orbit-bitset,I,O):",worst)
print("Distinct failure examples by output bitset:")
count=Counter((tag,r[6]) for tag,r in records)
for tag,B in sorted(count,key=lambda k:(k[0],k[1].bit_count(),k[1]))[:14]:
    print(tag,B,count[tag,B],min(r for typ,r in records if typ==tag and r[6]==B))
```
