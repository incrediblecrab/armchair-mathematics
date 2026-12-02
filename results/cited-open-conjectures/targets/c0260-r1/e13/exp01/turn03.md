```python
from itertools import combinations, permutations
from collections import Counter
import networkx as nx
from pysat.solvers import Minisat22

def edge(u,v):
    return min(u,v), max(u,v)

G = nx.Graph()
for o,n in [(0,15),(15,11),(26,11),(37,11)]:
    G.add_edges_from((o+i,o+(i+1)%n) for i in range(n))
G.add_edges_from([(0,3),(5,8),(10,13),(4,9),(14,25),(36,47)])
for h in range(3):
    o = 15+11*h
    G.add_edges_from([(1+5*h,o+2),(2+5*h,o+7)] +
                     [(o+a,o+b) for a,b in [(1,8),(0,5),(3,9),(4,6)]])
GE = sorted(edge(*e) for e in G.edges)
assert len(G)==48 and len(GE)==72 and all(d==3 for _,d in G.degree())

def check(J,W):
    assert set(W)=={edge(*e) for e in J.edges} and all(c in range(6) for c in W.values())
    for c in range(6):
        M = [e for e in W if W[e]==c]
        V = {v for e in M for v in e}
        assert len(V)==2*len(M)
        if c>=2:
            assert J.subgraph(V).number_of_edges()==len(M)

def formula(J,offset=0):
    E = sorted(edge(*e) for e in J.edges)
    ix = {e:i for i,e in enumerate(E)}
    var = lambda e,c: 1+6*(offset+ix[e])+c
    adj = {e:{edge(w,z) for w in e for z in J[w]}-{e} for e in E}
    F = []
    for e in E:
        row = [var(e,c) for c in range(6)]
        F.append(row)
        F.extend([-a,-b] for a,b in combinations(row,2))
        d2 = {f for m in adj[e] for f in adj[m]}-adj[e]-{e}
        for D,lo in [(adj[e],0),(d2,2)]:
            for f in D:
                if e<f:
                    F.extend([-var(e,c),-var(f,c)] for c in range(lo,6))
    return E,var,F

def decode(E,var,model):
    return {e:next(c for c in range(6) if var(e,c) in model) for e in E}

P = nx.petersen_graph()
pr,pl = (4,5,2,6),(10,11,12,13)
P0 = P.copy()
P0.remove_nodes_from([0,1])
B = P0.copy()
B.add_edges_from(zip(pr,pl))

def cutkey(e,f):
    return tuple(sorted((edge(*e),edge(*f))))

cuts = [cutkey(e,f) for e,f in combinations(GE,2) if not set(e)&set(f)]
ga = list(nx.isomorphism.GraphMatcher(G,G).isomorphisms_iter())
pending = set(cuts)
creps = []
while pending:
    e,f = min(pending)
    orb = {cutkey(tuple(a[x] for x in e),tuple(a[x] for x in f)) for a in ga}
    assert orb<=pending
    creps.append((e,f,len(orb)))
    pending -= orb
pa = [a for a in nx.isomorphism.GraphMatcher(P,P).isomorphisms_iter()
      if {a[0],a[1]}=={0,1}]
pending = set(permutations(range(4)))
maps = []
while pending:
    t = min(pending)
    orb = {tuple(pr.index(a[pr[j]]) for j in t) for a in pa}
    assert orb<=pending
    maps.append((t,len(orb)))
    pending -= orb
print("48-base automorphisms, independent cuts, cut orbits:",len(ga),len(cuts),len(creps))
print("root-bijection representatives and multiplicities:",maps,flush=True)

def joined(e,f,t):
    J = G.copy()
    J.remove_edges_from([e,f])
    J.add_edges_from((48+u,48+v) for u,v in P0.edges)
    J.add_edges_from((r,48+pr[j]) for r,j in zip(e+f,t))
    return J

def splice(WA,WB,hr,t):
    W = {e:c for e,c in WA.items() if max(e)<48}
    W.update({(48+u,48+v):c for (u,v),c in WB.items() if v<10})
    for i,(r,j) in enumerate(zip(hr,t)):
        c = WA[edge(r,48+i)]
        assert c == WB[edge(pr[j],pl[j])]
        W[edge(r,48+pr[j])] = c
    return W

# Two unrestricted four-stub relations. Gates select the root bijection;
# no host coloring, stub color, or internal palette is fixed.
EB,b,FB = formula(B,len(GE)+2)
sat = labeledsat = 0
failed = []
for e,f,mult in creps:
    hr,hl = e+f,tuple(range(48,52))
    A = G.copy()
    A.remove_edges_from([e,f])
    A.add_edges_from(zip(hr,hl))
    EA,a,FA = formula(A)
    assert len(EA)==len(GE)+2
    gate = lambda i,j: 1+6*(len(EA)+len(EB))+4*i+j
    F = FA+FB
    for i,(r,l) in enumerate(zip(hr,hl)):
        for j,(z,h) in enumerate(zip(pr,pl)):
            g = gate(i,j)
            F.extend([-g,-a(edge(r,l),c),b(edge(z,h),c)] for c in range(6))
            F.extend([-g,-a(edge(r,x),c),-b(edge(z,y),c)]
                     for x in A[r] if x!=l for y in B[z] if y!=h for c in range(2,6))
    with Minisat22(bootstrap_with=F) as s:
        for t,k in maps:
            ass = [gate(i,j) if t[i]==j else -gate(i,j) for i in range(4) for j in range(4)]
            if not s.solve(assumptions=ass):
                failed.append((e,f,t))
                continue
            m = {x for x in s.get_model() if x>0}
            W = splice(decode(EA,a,m),decode(EB,b,m),hr,t)
            check(joined(e,f,t),W)
            sat += 1
            labeledsat += mult*15*k
print("unrestricted SAT representatives, labeled SAT joins, unrestricted failures:",
      sat,labeledsat,failed,flush=True)

# Is the exceptional frozen profile actually realizable on this cubic host?
# If so, exhibit one whole joined coloring which changes no surviving host edge.
EG,v,FG = formula(G)
sample = None
t = (0,2,1,3)
D = ({2,3},{4,5},{4,5},{2,3})
with Minisat22(bootstrap_with=FG) as s:
    for e,f in cuts:
        ass = [v(e,0),v(f,1)]
        for r,old,allowed in zip(e+f,(e,e,f,f),D):
            ass.extend(-v(edge(r,x),c) for x in G[r] if edge(r,x)!=old
                       for c in range(6) if c not in allowed)
        if not s.solve(assumptions=ass):
            continue
        m = {x for x in s.get_model() if x>0}
        W0 = decode(EG,v,m)
        check(G,W0)
        WA = {k:c for k,c in W0.items() if k not in (e,f)}
        WA.update({edge(r,48+i):0 for i,r in enumerate(e+f)})
        WB = dict(zip(EB,map(int,"13040101201500"),strict=True))
        check(B,WB)
        J = joined(e,f,t)
        W = splice(WA,WB,e+f,t)
        check(J,W)
        L = nx.line_graph(J)
        ds = {(edge(*i),edge(*j)):d for i,row in nx.all_pairs_shortest_path_length(L)
              for j,d in row.items()}
        mins = [min(ds[i,j] for i,j in combinations([e for e in W if W[e]==c],2))
                for c in range(6)]
        sample = dict(cut=(e,f),partner_roots=tuple(pr[j] for j in t),
                      host_lex=''.join(str(W0[k]) for k in sorted(W0)),
                      joined_lex=''.join(str(W[k]) for k in sorted(W)),
                      sizes=tuple(Counter(W.values())[c] for c in range(6)),minima=mins)
        break
print("realized frozen-rule exception and repaired dot product (P offset 48):",sample)
```
