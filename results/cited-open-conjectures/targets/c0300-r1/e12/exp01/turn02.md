```python
from itertools import combinations, permutations, product
from collections import Counter
import networkx as nx
from pysat.solvers import Solver

C = nx.Graph()
for path in [(0,1,2,3,4,0),(4,5,6,0),(6,7,8,1),(8,9,10,2),(11,12,13,14,15,11)]:
    nx.add_path(C,path)
C.add_edges_from(zip((3,5,7,9,10),range(11,16)))
R = nx.Graph()
for a in (0,6):
    b,u,v,c,d = range(a+1,a+6)
    for path in [(a,u,b),(a,v,b),(a,c,d,b),(12,u),(13,v)]:
        nx.add_path(R,path)
R.add_edge(12,13)

colors = range(5)
pairs = [sum(1<<j for j in c) for c in combinations(colors,2)]
renamings = [{m:sum(1<<p[j] for j in colors if m>>j&1) for m in pairs}
             for p in permutations(colors)]
types = sorted({min(tuple(r[x] for x in t) for r in renamings)
                for t in product(pairs,repeat=3)})

def port_laws(G,deleted):
    ports = sorted(G[deleted])
    H = G.copy()
    H.remove_node(deleted)
    def lit(v,j): return 5*v+j+1
    laws = {}
    with Solver(name='g3') as s:
        for v in H:
            for c in combinations(colors,3):
                s.add_clause([-lit(v,j) for j in c])
            for c in combinations(colors,4):
                s.add_clause([lit(v,j) for j in c])
        for u,v in H.edges:
            for j in colors:
                s.add_clause([-lit(u,j),-lit(v,j)])
        for t in types:
            if not s.solve(assumptions=[lit(v,j) for v,m in zip(ports,t)
                                       for j in colors if m>>j&1]):
                continue
            sol = set(s.get_model())
            law = {v:sum(1<<j for j in colors if lit(v,j) in sol) for v in sorted(H)}
            assert all(m.bit_count()==2 for m in law.values())
            assert all(not law[u]&law[v] for u,v in H.edges)
            assert tuple(law[v] for v in ports)==t
            laws[t] = tuple(law.values())
    return laws

names = ['C-0','C-11','R-x']
laws = [port_laws(C,0),port_laws(C,11),port_laws(R,12)]
print('Extendible ordered port triples mod color permutations:',list(zip(names,map(len,laws))))
options = {}
pairinfo = [(0,1,((1,1,2),)),(0,2,((1,1,2),(1,2,2))),(1,2,((1,1,2),(1,2,2)))]
for i,j,patterns in pairinfo:
    cases = [(p,d) for pat in patterns for d in sorted(set(permutations(pat)))
             for p in permutations(range(3))]
    options[i,j] = {}
    covered = set()
    for a,b in product(laws[i],laws[j]):
        right = sorted({tuple(r[x] for x in b) for r in renamings})
        good = []
        for p,d in cases:
            count = sum(all((not (a[k]&row[p[k]])) if d[k]==1 else
                            (31^(a[k]|row[p[k]])).bit_count()>=2 for k in range(3))
                        for row in right)
            good.append(count)
            if count: covered.add((p,d))
        options[i,j][a,b] = tuple(good)
    print(names[i],names[j],'five-row certificates:',len(covered),'of',len(cases))

def quality(triple):
    counts = [n for i,j,_ in pairinfo for n in options[i,j][triple[i],triple[j]]]
    return (sum(n>0 for n in counts),min(counts),sum(counts))

fixed = max(product(*laws),key=quality)
print('Best fixed triple (cases covered, min, sum of compatible distinct right port images):',
      quality(fixed))
for name,D,t in zip(names,laws,fixed):
    print(name,'port masks',t,'vertex masks in increasing undeleted vertex order',D[t])
for i,j,_ in pairinfo:
    print(names[i],names[j], 'counts of compatible right port images per case:',
          sorted(Counter(options[i,j][fixed[i],fixed[j]]).items()))
```
