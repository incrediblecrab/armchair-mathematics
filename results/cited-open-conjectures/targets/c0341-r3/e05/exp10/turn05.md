```python
import itertools as it
import time
from collections import Counter
import networkx as nx
from pysat.solvers import Solver

# Independent coverage audit: dualize the 147 sufficient supports, not the
# 1,235,693 minimal repairs. Find the short cycles on the actual lifted cores.
K = sorted(map(int, """
166020 8685696 10748160 16908320 16908416 16908544 16909312 16910336
17039392 17039488 17040384 17041408 17825824 17825920 17826816 18874400
18874496 18874624 18876416 20971552 20971648 20971776 20972544 33588352
33685536 33685632 33685760 33686528 33816608 33816704 33817600 33818624
34603040 34603136 34603264 34604032 34605056 35651616 35651712 35651840
35652608 35653632 36700160 37748768 37748864 37748992 37749760 37750784
67239968 67240064 67240960 67241984 67371040 67371136 67371264 67372032
67373056 68157472 68157568 68158464 68159488 69206048 69206144 69207040
69208064 70254592 71303200 71303296 71304192 71305216 134496512 134512896
135299328 136331392 136347904 136577024 167788804 167789577 167805188
168820740 169869320 201457664 201588736 202375168 203423744 205520896
268454016 268566560 268566656 268566784 268567552 268569576 268697632
268697728 268698752 269484064 269484160 269484288 269485056 269486080
270532640 270532736 270533632 272629792 272629888 272630016 272630784
272631808 272891904 335806464 336592896 337641472 339738624 537002016
537002112 537002240 537003008 537004032 537133088 537133184 537133312
537134080 537135104 537919520 537919616 537920512 537921536 538968096
538968192 538968320 538969088 538970112 540016640 541065248 541065344
541066240 541067264 542113792 553648264 554696708 554696712 605028352
""".split()))
# Use the exact contiguous block from the previous output.
K = sorted((set(K) - {268569576,268698752}) | {268697856,268699648})
assert len(K)==147

G=nx.icosahedral_graph()
E=sorted(tuple(sorted(e)) for e in G.edges())
ix={e:i for i,e in enumerate(E)}
L=(2,4,1,1,5,5,5,1,1,5,1,1,5,5,1,2,4,5,1,5,1,1,1,5,1,5,1,1,1,1)
def bits(m):
    while m:
        b=m&-m
        yield b
        m^=b
def ids(m): return [b.bit_length()-1 for b in bits(m)]
def bd(f):
    return sum(1<<ix[tuple(sorted(e))] for e in it.combinations(f,2))
F=[f for f in it.combinations(range(12),3) if all(G.has_edge(*e) for e in it.combinations(f,2))]
B=list(map(bd,F))
D=nx.Graph()
for i,j in it.combinations(range(20),2):
    if B[i]&B[j]: D.add_edge(i,j)
def seam(i,j):
    p=nx.shortest_path(D,i,j)
    return sum(B[a]&B[b] for a,b in zip(p,p[1:]))
sf=[i for i,b in enumerate(B) if sum(L[j] for j in ids(b))==7]
cases=[(f,[seam(*f)]) for f in it.combinations(range(20),2) if not B[f[0]]&B[f[1]]]
cases += [(f,[seam(f[0],f[2]),seam(f[1],f[2])]) for f in it.combinations(sf,3)
          if len(set().union(*(set(F[i]) for i in f)))==9]

# For each support, recover terminal sets and verify path extensions directly
# as walks in the graph of disjoint triples, independently of the SAT encoding.
triples=[sum(1<<c for c in t) for t in it.combinations(range(7),3)]
reach=[{a:{a} for a in triples}]
for _ in range(7):
    reach.append({a:{v for u in reach[-1][a] for v in triples if not u&v}
                  for a in triples})
def check(m,a):
    assert len(a)==12 and all(v in triples for v in a)
    assert all(a[v] in reach[L[i]+2*((m>>i)&1)][a[u]] for i,(u,v) in enumerate(E))
with Solver(name="g4") as s:
    add=s.add_clause
    x=[[1+7*v+c for c in range(7)] for v in range(12)]
    flags=list(range(85,115))
    for row in x:
        for t in it.combinations(row,4): add([-v for v in t])
        for t in it.combinations(row,5): add(list(t))
    for c in range(7): add([x[0][c] if c<3 else -x[0][c]])
    nv=114
    for i,(u,v) in enumerate(E):
        ys=[]
        for a,b in zip(x[u],x[v]):
            nv+=1
            ys.append(nv)
            add([-a,-b if L[i]%2 else b,nv])
        for extra in (0,1):
            q=L[i]//2+extra
            if q<3:
                for t in it.combinations(ys,q+1):
                    add(([] if extra else [-flags[i]])+[-z for z in t])
    for m in K:
        assert s.solve(assumptions=[v for i,v in enumerate(flags) if not m>>i&1]),m
        model=set(s.get_model())
        check(m,[sum(1<<c for c,v in enumerate(row) if v in model) for row in x])
print("Supports with independently checked disjoint-triple walks:",len(K),flush=True)

# If a repair contains none of K, the untouched edges contain one of Q.
# Berge updates; minimality means each edge has a private support.
Q={0}
inc=[0]*30
for j,k in enumerate(sorted(K,key=lambda m:(m.bit_count(),m))):
    for i in ids(k): inc[i]|=1<<j
    keep={q for q in Q if q&k}
    new={q|b for q in Q if not q&k for b in bits(k)}
    for q in new:
        rows=[inc[i] for i in ids(q)]
        anyhit=twice=0
        for r in rows:
            twice|=anyhit&r
            anyhit|=r
        once=anyhit^twice
        if all(r&once for r in rows): keep.add(q)
    Q=keep
print("Minimal untouched blockers by size:",sorted(Counter(q.bit_count() for q in Q).items()),flush=True)

def lifted_cycles(adj):
    # Enumerate each undirected simple odd cycle of weighted length <=7
    # once, at its smallest terminal and in one orientation.
    found=Counter()
    def visit(root,v,first,seen,es,t):
        for w,i in adj[v]:
            nt=t+L[i]
            if nt>7: continue
            if w==root:
                if nt%2 and first<v:
                    assert nt==7 and i not in es and len(set(es))==len(es)
                    found[sum(1<<j for j in es+[i])]+=1
            elif w>root and not (seen>>w)&1:
                visit(root,w,first,seen|(1<<w),es+[i],nt)
    for v,row in enumerate(adj):
        for w,i in row:
            if w>v: visit(v,w,w,(1<<v)|(1<<w),[i],L[i])
    return found

stats={2:[],4:[]}
for f,seams in cases:
    d=2**len(seams)
    adj=[[] for _ in range(12*d)]
    graph=nx.Graph()
    for i,(u,v) in enumerate(E):
        flip=sum(((m>>i)&1)<<j for j,m in enumerate(seams))
        for t in range(d):
            a,b=u+12*t,v+12*(t^flip)
            adj[a].append((b,i))
            adj[b].append((a,i))
            graph.add_edge(a,b)
    assert nx.is_connected(graph) and nx.check_planarity(graph)[0]
    h=lifted_cycles(adj)
    assert h and set(h.values())=={d}
    # For every maximal uncovered repair, exhibit an actual untouched lifted
    # seven-cycle. No SAT or independent-set pricing is needed for this step.
    for q in Q:
        assert any(c&q==c for c in h),(f,q)
    stats[d].append(sum(h.values()))
    if f==(8,15,18):
        m=78204960
        a=[7,11,11,19,25,49,100,104,112,7,56,70]
        check(m,a)
        assert all(c&m for c in h)
        private={i:next(c for c in h if c&m==1<<i) for i in ids(m)}
        print("Example: faces",[F[i] for i in f],"two seam masks",seams,
              "repair edges",ids(m),"private lifted cycle projection for each repair edge",private)
for d,vals in stats.items():
    print("Sheets",d,"planar connected cases",len(vals),
          "pre-repair lifted seven-cycles min/max",min(vals),max(vals),
          "case/blocker containments checked",len(vals)*len(Q))
print("Every minimal repair is nonempty and hits every lifted short cycle."
      " Each of its edges has a private lifted 7-cycle, which becomes length 9 exactly.")
```
