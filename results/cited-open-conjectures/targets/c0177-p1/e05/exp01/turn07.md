```python
import base64, itertools as it, zlib
from collections import Counter
import networkx as nx
from pysat.solvers import Solver

small = "eNpt1E1vwyAMBuB7/5RNnAiyaAJKpO5Gum5abz30/0szkISP5JY8emtsCB3fBo386v1l4icFjrRbpvhiYCZv4fvyyS8ImmDGER94g1UsgVsk3rDPoh0SGhwasU1GotoyCgyB5UwPv40M8FPKApx5bsJ1LAoUoPxFbx2GX2lOzUCPrFeEqM636viR9V6q4CxPJmlqVYKtNE3Gq/pOtNqDhQ6P6kAsWWfeCRfqAnysGmfnSXmyorNVh9CvpL8TPWQlr3aFvd9VVeyXbKm8i6nuo1YKqtsshc40jbXKcLSHrORssWe7EphGKa7GWdfqoQJ/B5T6bVSmCpvavJNWdrLWIWZbDV+l9vsJFWpBqFrHeMa1bhOLqVbFqmVdN01stLjX2p9mw5dqgG9j1iWdJvfblZrqcoX+RHWZDTcg7XrZ73U9+SqrDWdFm40asy9ha12nUKWm76zqLGu1Wtr1UAGeJ+qLfdh1v0Px30Lz7iAsMPIFyxo6Swrvf13JXNk="
bases = zlib.decompress(base64.b64decode(small)).splitlines()
radii = (1, 1, 2, 3)
def var(v,c):
    return 4*v+c+1
def vertex_clauses(n):
    return ([[var(v,c) for c in range(4)] for v in range(n)] +
            [[-var(v,c),-var(v,d)] for v in range(n) for c,d in it.combinations(range(4),2)])
def conflicts(dist):
    return [[-var(v,c),-var(w,c)] for v,row in dist.items() for w,d in row.items()
            if v<w for c,r in enumerate(radii) if d<=r]
def model(s,n):
    m=set(s.get_model())
    sets=[[v for v in range(n) if var(v,c) in m] for c in range(4)]
    assert sum(map(len,sets))==n and set.union(*map(set,sets))==set(range(n))
    return sets
def bad_pairs(sets,dist):
    return [(c,a,b,dist[a][b]) for c,V in enumerate(sets) for a,b in it.combinations(V,2)
            if dist[a][b]<=radii[c]]
def text(sets,n):
    return "".join(next("ABCD"[c] for c,V in enumerate(sets) if v in V) for v in range(n))

def fragment_orbits(code):
    g=nx.from_graph6_bytes(code)
    es=sorted(tuple(sorted(e)) for e in g.edges)
    aut=list(nx.isomorphism.GraphMatcher(g,g).isomorphisms_iter())
    out=[[],[]]
    for side,items in enumerate((
        ((e,f) for e,f in it.combinations(es,2) if set(e).isdisjoint(f)),
        ((e,) for e in es))):
        todo=set(items)
        while todo:
            cut=min(todo)
            im={tuple(sorted(tuple(sorted((f[a],f[b]))) for a,b in cut)) for f in aut}
            assert im<=todo
            todo-=im
            h=g.copy()
            if side==0:
                h.remove_edges_from(cut);p=sum(cut,())
            else:
                (a,b),=cut
                p=tuple(sorted(set(g[a])-{b}))+tuple(sorted(set(g[b])-{a}))
                h.remove_nodes_from((a,b))
                assert all(not h.has_edge(x,y) for x,y in it.combinations(p,2))
            lab={v:i for i,v in enumerate(sorted(h))}
            h=nx.relabel_nodes(h,lab)
            out[side].append((h,tuple(lab[v] for v in p),len(im),(code.decode(),cut,p)))
    return out

by_n={}
for s in bases:
    n=s[0]-63
    if n<=14:
        L,R=by_n.setdefault(n,([],[]))
        l,r=fragment_orbits(s)
        L.extend(l);R.extend(r)
stats=Counter()
first_low=first_shortcut=None
for nl,nr in sorted(it.product(by_n,repeat=2),key=lambda p:(sum(p),p)):
    if nl+nr>24:
        continue
    for (a,lp,lw,linfo),(b,rp,rw,rinfo) in it.product(by_n[nl][0],by_n[nr][1]):
        n=len(a)+len(b)
        rr=tuple(len(a)+v for v in rp)
        b1=nx.relabel_nodes(b,lambda i:i+len(a))
        h=nx.Graph()
        h.add_nodes_from(range(n)); h.add_edges_from(a.edges); h.add_edges_from(b1.edges)
        fragment_dist=dict(nx.all_pairs_shortest_path_length(h))
        fragment_cls=vertex_clauses(n)+conflicts(fragment_dist)
        for perm in it.permutations(lp):
            links=list(zip(perm,rr))
            h.add_edges_from(links)
            dist=dict(nx.all_pairs_shortest_path_length(h))
            assert all(len(row)==n for row in dist.values()) and all(d==3 for _,d in h.degree)
            high_ban=[-var(v,c) for v in lp+rr for c in (2,3)]
            label=(linfo,rinfo,perm,rr,nx.to_graph6_bytes(h,header=False).strip().decode())
            with Solver(name="g3",bootstrap_with=vertex_clauses(n)+conflicts(dist)) as s:
                low=s.solve(assumptions=high_ban)
                if not low:
                    assert s.solve()
                wit=model(s,n)
                assert not bad_pairs(wit,dist)
                if low:
                    assert not (set(lp+rr)&set(wit[2]+wit[3]))
                if not low and first_low is None:
                    # Exhaust every assignment of the eight low port colours,
                    # and locate every position where just one C suffices.
                    patterns=[]
                    for bits in range(256):
                        ass=[var(v,(bits>>i)&1) for i,v in enumerate(lp+rr)]
                        if s.solve(assumptions=ass):
                            patterns.append(bits)
                    oneC={}
                    for w in lp+rr:
                        ass=[var(w,2)]+[-var(v,c) for v in lp+rr if v!=w for c in (2,3)]
                        if s.solve(assumptions=ass):
                            cert=model(s,n);assert not bad_pairs(cert,dist)
                            oneC[w]=text(cert,n)
                    assert not patterns and oneC
                    first_low=label
                    print("Smallest-order witness needing a high port:",label,
                          "feasible all-low patterns / 256:",len(patterns),
                          "single-C positions and full witnesses:",oneC,flush=True)
            stats[n,"orbit",low]+=1
            stats[n,"weighted",low]+=lw*rw

            # Seek an actual colouring which passes every single-join test
            # while a two-join path makes it invalid. The right ports are
            # independent by girth, so the two D endpoints must be on the right.
            if first_shortcut is None:
                choices=[(v,y) for (u,v),(x,y) in it.combinations(links,2)
                         if a.has_edge(u,x) and fragment_dist[v].get(y,100)>3]
                if choices:
                    single={i:row.copy() for i,row in fragment_dist.items()}
                    for u in a:
                        for v in b1:
                            d=min(fragment_dist[u].get(x,100)+1+fragment_dist[y].get(v,100)
                                  for x,y in links)
                            single[u][v]=single[v][u]=d
                    with Solver(name="g3",bootstrap_with=vertex_clauses(n)+conflicts(single)) as relaxed:
                        for v,y in choices:
                            if relaxed.solve(assumptions=[var(v,3),var(y,3)]):
                                fake=model(relaxed,n)
                                assert not bad_pairs(fake,single) and bad_pairs(fake,dist)
                                first_shortcut=label
                                print("One-join false positive:",label,
                                      "relaxed witness:",text(fake,n),
                                      "forbidden (colour 0..3, endpoints, full distance):",bad_pairs(fake,dist),
                                      "valid witness for same graph:",text(wit,n),flush=True)
                                break
            h.remove_edges_from(links)

for n in sorted({k[0] for k in stats}):
    print("order",n,"direct full-distance results (all-low SAT, all-low UNSAT but full SAT):",
          "orbit/matching",(stats[n,"orbit",True],stats[n,"orbit",False]),
          "labelled",(stats[n,"weighted",True],stats[n,"weighted",False]),flush=True)
print("Two-join false-positive example found:",first_shortcut is not None,flush=True)
```
