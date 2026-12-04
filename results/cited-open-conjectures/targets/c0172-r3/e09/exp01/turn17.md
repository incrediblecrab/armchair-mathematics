```python
import itertools as I
import random, time
from collections import Counter
import networkx as nx

def edge(a,b):
    return min(a,b),max(a,b)

n=27
G=nx.cycle_graph(22)
G.add_edges_from([(22,23),(22,24),(22,25),(22,26),(23,24),(25,26)])
pos=0
for h,k in zip((22,23,24,22,25,26),(4,3,4,4,4,3)):
    G.add_edges_from((h,j%22) for j in range(pos,pos+k+1))
    pos+=k
J=[v for v in range(22) if G.degree(v)==4]
F={edge(x,y) for v in range(22) if G.degree(v)==3 for x,y in I.combinations(G[v],2)}
clauses=[]
for v in J:
    l,r=(v-1)%22,(v+1)%22
    h,=set(G[l])&set(G[v])&set(range(22,27))
    g,=set(G[r])&set(G[v])&set(range(22,27))
    p=(edge(h,g),edge(l,r))
    q=(edge(g,l),edge(h,r))
    A={frozenset({a,b}-F) for a,b in I.product(p,q)}
    B={frozenset({edge(x,y) for x,y in I.combinations(t,2)}-F)
       for t in I.combinations(G[v],3)}
    assert A==B
    clauses.extend((p,q))

def decision(F,C,want_counts=False):
    # Every candidate is a minor/subgraph of each corresponding original choice.
    # An option already in F (or a collapsed loop) discharges its disjunction.
    H=nx.Graph()
    H.add_edges_from(F)
    rows=[]
    for row in C:
        if any(a==b or (a,b) in F for a,b in row):
            continue
        row=tuple(sorted(set(row)))
        rows.append(row)
    rows.sort(key=len)
    count=Counter()
    def dfs(i):
        if not nx.check_planarity(H)[0]:
            count[i,'nonplanar']+=1
            return False
        count[i,'planar']+=1
        if i==len(rows):
            return True
        if any(H.has_edge(*e) for e in rows[i]):
            return dfs(i+1)
        for e in rows[i]:
            H.add_edge(*e)
            ok=dfs(i+1)
            H.remove_edge(*e)
            if ok:
                return True
        return False
    possible=dfs(0)
    return (possible,rows,count) if want_counts else possible

start=time.monotonic()
stop=start+240
assert not decision(F,clauses)
print("fixed edges",len(F),"junctions",J,"two binary edge disjunctions per junction",clauses,flush=True)
# At least one disjunction per junction is necessary (all 22 rim centers are essential).
# Find all inclusion-minimal obstructions among the 12 binary disjunctions.
masks=[]
sizes=Counter()
for word in sorted(I.product((1,2,3),repeat=6),key=lambda w:(sum(i.bit_count() for i in w),w)):
    mask=sum(z<<(2*j) for j,z in enumerate(word))
    if any((m&mask)==m for m in masks):
        continue
    chosen=[c for i,c in enumerate(clauses) if mask>>i&1]
    if not decision(F,chosen):
        masks.append(mask)
        sizes[len(chosen)]+=1
print("inclusion-minimal binary obstruction sizes",dict(sizes),"first masks",masks[:16],
      "seconds",round(time.monotonic()-start,1),flush=True)

def shrink(mask,seed):
    rng=random.Random(seed)
    P={v:{v} for v in range(n)}
    f=F.copy()
    c=[r for i,r in enumerate(clauses) if mask>>i&1]
    ops=[]
    # Only contract fixed edges; deleting fixed edges is also sound. Once two
    # options coincide or one is forced, normalize the positive constraints.
    def normalize(f,c):
        f=set(f)
        changed=True
        while changed:
            changed=False
            left=[]
            for row in c:
                if any(a==b or (a,b) in f for a,b in row):
                    continue
                row=tuple(sorted(set(row)))
                if len(row)==1:
                    f.add(row[0])
                    changed=True
                else:
                    left.append(row)
            c=list(dict.fromkeys(left))
        return f,c
    f,c=normalize(f,c)
    while True:
        candidates=sorted(f)
        rng.shuffle(candidates)
        for a,b in candidates:
            def rem(e):
                x,y=e
                return edge(a if x==b else x,a if y==b else y)
            ff={rem(e) for e in f}-{(a,a)}
            cc=[tuple(rem(e) for e in row) for row in c]
            ff,cc=normalize(ff,cc)
            if not decision(ff,cc):
                f,c=ff,cc
                P[a]|=P.pop(b)
                ops.append(('contract',a,b))
                break
        else:
            break
    candidates=sorted(f)
    rng.shuffle(candidates)
    for e in candidates:
        ff=f-{e}
        if not decision(ff,c):
            f=ff
            ops.append(('delete',*e))
    ids=list(range(len(c)))
    rng.shuffle(ids)
    delrows=set()
    for i in ids:
        cc=[z for j,z in enumerate(c) if j not in delrows|{i}]
        if not decision(f,cc):
            delrows.add(i)
    c=[z for j,z in enumerate(c) if j not in delrows]
    active=sorted({x for e in f for x in e}|{x for row in c for e in row for x in e})
    return (len(c),len(active),len(f)),sorted(f),c,{a:sorted(P[a]) for a in active},ops

best=None
for i in range(72):
    if time.monotonic()>stop-4:
        break
    m=masks[i%len(masks)]
    z=shrink(m,91831+i)
    if best is None or z[0]<best[0]:
        best=(*z,m)
        print("smaller universal obstruction quotient",z[0],"iteration",i,flush=True)
    if z[0][0]==0:
        break
size,f,c,p,ops,m=best
ok,rows,stats=decision(set(f),c,True)
assert not ok
# Independent replay: apply the recorded contractions to every individual choice,
# verifying the final clauses and fixed edges are present after contraction.
lab=list(range(n))
for op,a,b in ops:
    if op=='contract':
        lab=[a if x==b else x for x in lab]
def image(e):
    return edge(lab[e[0]],lab[e[1]])
oldC=[z for j,z in enumerate(clauses) if m>>j&1]
for chosen in I.product(*oldC):
    E={image(e) for e in F.union(chosen)}
    assert set(f)<=E and all(any(e in E for e in row) for row in c)
kinds=Counter()
for chosen in I.product(*c):
    H=nx.Graph()
    H.add_edges_from(f)
    H.add_edges_from(chosen)
    ok,K=nx.check_planarity(H,counterexample=True)
    assert not ok
    K=K.copy()
    K.remove_nodes_from(list(nx.isolates(K)))
    while (v:=next((x for x in K if K.degree(x)==2),None)) is not None:
        a,b=K[v]
        assert a!=b and not K.has_edge(a,b)
        K.remove_node(v)
        K.add_edge(a,b)
    if nx.is_isomorphic(K,nx.complete_graph(5)):
        kinds['K5']+=1
    else:
        assert nx.is_isomorphic(K,nx.complete_bipartite_graph(3,3))
        kinds['K33']+=1
print("BEST: residual clauses / active vertices / fixed edges",size,
      "starting binary rows",[j for j in range(12) if m>>j&1],
      "branch sets",p,"fixed",f,"disjunctions",c,"operations",ops,
      "Kuratowski verification of every reduced assignment",dict(kinds),
      "elapsed",round(time.monotonic()-start,1),flush=True)
```
