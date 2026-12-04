```python
from itertools import combinations, product, permutations, combinations_with_replacement
from collections import Counter
import networkx as nx
from pysat.solvers import Solver

Q = nx.Graph()
for i in range(7):
    Q.add_edges_from([(i,(i+1)%7),(i,7+i),(7+i,7+(i+2)%7)])
Q.remove_node(9)
Q.remove_edge(0,1)

def mask(xs):
    return sum(1 << x for x in xs)

def kmasks(G,k):
    adj = {v:mask(G[v]) for v in G}
    def gen(p,s,r):
        while p.bit_count() >= r:
            b = p & -p
            p ^= b
            if r == 1:
                yield s|b
            else:
                yield from gen(p & ~adj[b.bit_length()-1], s|b, r-1)
    return gen(mask(G),0,k)

def cofacial(G,A):
    H = G.copy()
    H.add_node(30)
    H.add_edges_from((30,x) for x in A)
    return nx.check_planarity(H)[0]

print("DISJOINT: triples passing separate face and degree tests; then joint face test")
for v in sorted(Q):
    H = Q.copy()
    H.remove_node(v)
    ports = [u for u in H if H.degree(u)<3]
    five, three = list(kmasks(H,5)), list(kmasks(H,3))
    hits = [frozenset(s) for k in range(min(6,len(ports))+1)
            for s in combinations(ports,k)
            if all(mask(s)&m for m in five) and cofacial(H,s)]
    separate = joint = 0
    for ts in combinations_with_replacement(hits,3):
        if any(sum(u in t for t in ts)>3-H.degree(u) for u in ports):
            continue
        separate += 1
        # Six leaves of two claws and the opposite center give seven.
        # If three untouched core vertices are independent, the two claws
        # must have a leaf-to-leaf edge, hence are joined outside the core.
        J = nx.empty_graph(3)
        for i,j in combinations(range(3),2):
            t = mask(ts[i]|ts[j])
            if any(not (m&t) for m in three):
                J.add_edge(i,j)
        if all(cofacial(H,set().union(*(ts[i] for i in c)))
               for c in nx.connected_components(J)):
            joint += 1
            print("joint survivor",v,[sorted(t) for t in ts],sorted(J.edges))
    print(v,separate,joint)

C = (14,15,16)
F,D = (17,18,19,20,21),(22,23,24)
base = Q.copy()
for c,ls in zip(C,[(17,18,19),(17,20,21),D]):
    base.add_edges_from((c,l) for l in ls)

ports = sorted(v for v in Q if Q.degree(v)<3)
faces = [set(s) for k in range(len(ports)+1) for s in combinations(ports,k) if cofacial(Q,s)]
five = list(kmasks(Q,5))
trans = [s for s in faces if all(mask(s)&m for m in five)]
assert trans == [{1,2,11}] and all(Q.degree(v)==2 for v in ports)
assert all(not ({1,2,11} <= s and s & {0,7}) for s in faces)

# Permutations preserving the three designated claws and pointwise fixing Q.
group = []
for swap in (False,True):
    a,b = ((20,21),(18,19)) if swap else ((18,19),(20,21))
    for aa,bb,dd in product(permutations(a),permutations(b),permutations(D)):
        group.append(dict(zip((-1,)+F+D,(-1,17)+aa+bb+dd)))

def edge(x,y):
    return (min(x,y),max(x,y))

nbase = Counter()
tight = Counter()
capHist = Counter()
minHist = Counter()
example = {}
print("SHARED: fixed-core labels, quotienting by the 48 claw symmetries")
for da in product(D,repeat=3):
    for fa in product((-1,)+F,repeat=2):
        a = da+fa
        if a != min(tuple(g[x] for x in a) for g in group):
            continue
        stabilizer = [g for g in group if all(g[x]==x for x in a)]
        G = base.copy()
        G.add_edges_from((u,x) for u,x in zip((1,2,11,0,7),a) if x!=-1)
        if max(dict(G.degree()).values())>3 or any(nx.triangles(G).values()):
            continue
        if not nx.check_planarity(G)[0]:
            continue
        attached = fa != (-1,-1)
        nbase[attached] += 1
        E = [(x,y) for x,y in combinations(F+D,2)
             if G.degree(x)<3 and G.degree(y)<3 and not (set(G[x]) & set(G[y]))
             and not (attached and x in F and y in D)]
        ids = {e:i+1 for i,e in enumerate(E)}
        cnf = []
        for u in F+D:
            inc = [i for e,i in ids.items() if u in e]
            cnf.extend([-i for i in s] for s in combinations(inc,4-G.degree(u)))
        for x,y,z in combinations(F+D,3):
            es = [(x,y),(x,z),(y,z)]
            if all(e in ids for e in es):
                cnf.append([-ids[e] for e in es])
        em = [mask(e) for e in E]
        hit = set()
        for m in kmasks(G,10):
            clause = tuple(i+1 for i,e in enumerate(em) if e&m==e)
            if not clause:
                break
            hit.add(clause)
        else:
            with Solver(name='g3', bootstrap_with=cnf+list(hit)) as sol:
                for i in ids.values():
                    sol.add_clause([i,-i])
                while sol.solve():
                    chosen = {i for i in sol.get_model() if i>0}
                    sol.add_clause([-i if i in chosen else i for i in ids.values()])
                    sel = tuple(e for e,i in ids.items() if i in chosen)
                    if any(tuple(sorted(edge(g[x],g[y]) for x,y in sel))<sel for g in stabilizer):
                        continue
                    K = G.copy()
                    K.add_edges_from(sel)
                    if not nx.check_planarity(K)[0]:
                        continue
                    assert not any(nx.triangles(K).values()) and max(dict(K.degree()).values())<=3
                    assert next(kmasks(K,10),None) is None
                    nine = list(kmasks(K,9))
                    if not nine:
                        print("ALPHA BELOW NINE", sorted(K.edges()),flush=True)
                        raise SystemExit
                    tight[attached] += 1
                    cm = mask(C)
                    cls = [mask(j for j,m in enumerate(nine) if (cm&m).bit_count()==h)
                           for h in range(4)]
                    col = {v:mask(j for j,m in enumerate(nine) if m>>v&1)
                           for v in K if v not in C}
                    best = 7
                    for x,y,z in combinations(col,3):
                        p,q,r = col[x],col[y],col[z]
                        one,two,three = p|q|r,(p&q)|(p&r)|(q&r),p&q&r
                        val = max(h+(3 if b&three else 2 if b&two else 1 if b&one else 0)
                                  for h,b in enumerate(cls) if b)
                        best = min(best,val)
                        capHist[val] += 1
                        if val not in example:
                            example[val] = (a,sel,C+(x,y,z),len(nine))
                        if val<=2:
                            S = C+(x,y,z)
                            sm = mask(S)
                            aw = max(4*len(I)+(mask(I)&sm).bit_count()
                                     for I in nx.find_cliques(nx.complement(K)))
                            print("COUNTEREXAMPLE",sorted(K.edges()),"S",S,"alpha_w",aw,
                                  "8alpha_w",8*aw,"3w(V)",3*(4*len(K)+6),flush=True)
                            raise SystemExit
                    minHist[best] += 1
print("shared port assignments and tight completions by F touching core:",dict(nbase),dict(tight))
print("six-set capacity histogram",sorted(capHist.items()),"graph minima",sorted(minHist.items()))
print("least-capacity example",example[min(example)] if example else None)
```
