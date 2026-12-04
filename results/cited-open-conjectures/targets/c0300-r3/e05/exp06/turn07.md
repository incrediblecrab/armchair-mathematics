```python
from itertools import combinations, permutations, product
from collections import Counter
from fractions import Fraction
import networkx as nx
import numpy as np
from scipy.optimize import linprog, milp, Bounds, LinearConstraint
from pysat.card import CardEnc, EncType
from pysat.solvers import Solver

B = range(4)
NB = [tuple(j for j in B if i != j) for i in B]
edges = list(combinations(B, 2))
sharp = nx.Graph([(0,4),(4,1),(0,5),(5,1),(0,2),(2,3),(3,1),(5,6)])
G = nx.Graph()
for i in B:
    G.add_edges_from((7*i+u,7*i+v) for u,v in sharp.edges)
for i,j in edges:
    a = 4 if i^1 == j else 6
    G.add_edge(7*i+a,7*j+a)
assert nx.check_planarity(G)[0] and max(dict(G.degree()).values()) == 3
assert not any(nx.triangles(G).values())
roles = [tuple(7*i+v for i in B for v in group)
         for group in [(0,1),(2,3),(4,),(5,),(6,)]]
patterns = {}
alpha = 0
for S in nx.find_cliques(nx.complement(G)):
    alpha = max(alpha,len(S))
    if len(S) == 11:
        m = sum(1<<v for v in S)
        key = tuple(len(set(S).intersection(R)) for R in roles)
        patterns[key] = min(patterns.get(key,m),m)
assert alpha == 11
A = np.array([(1,)+key for key in patterns]).T
rhs = [28]+[11*len(R) for R in roles]
lp = linprog(np.zeros(len(patterns)), A_eq=A,b_eq=rhs,method="highs-ds")
assert lp.success
z = [Fraction(float(x)).limit_denominator(10**6) for x in lp.x]
assert min(z)>=0 and all(sum(int(a)*x for a,x in zip(row,z))==b for row,b in zip(A,rhs))
print("Explicit all-sharp 28/11 certificate. Choose a representative with the following probability,",
      "then average over block permutations preserving {01,23} and independent internal reversals (01)(23).")
for (key,m),x in zip(patterns.items(),z):
    if x:
        print("probability, role counts, four local independent-set masks:",
              x/28,key,tuple((m>>(7*i))&127 for i in B))
print("unit-weight alpha,n:",alpha,len(G),flush=True)

codes = ["GPq?jG","OqMB?KO?G@?A?B?@?AO?B","OhcGGc@GG?_@?@O?_@K@@",
         "OhcGIC@?GC_@?@?C__K@@","OhdGGC@?G?_@?H?C_GKC@",
         "OlCHGD@?G?_H@@?A`?K?`","Ohc?G?D_o?GPHA??ACGQA"]
pieces = []
for k,code in enumerate(codes):
    g = nx.from_graph6_bytes(code.encode())
    aut = list(nx.isomorphism.GraphMatcher(g,g).isomorphisms_iter())
    for r in sorted(g):
        if g.degree(r)==3 and r==min(f[r] for f in aut):
            h = g.copy()
            h.remove_node(r)
            p = (3,8) if k in (1,4) else (5,13) if (k,r) in (
                (2,4),(3,1),(3,4),(6,11),(6,12)) else (2,5)
            pieces.append(((k,r),h,tuple(sorted(g[r])),Fraction(*p)))
q=nx.Graph()
for i in range(7):
    q.add_edges_from([(i,(i+1)%7),(i,7+i),(7+i,7+(i+2)%7)])
q.remove_node(9)
q.remove_edge(0,1)
pieces.extend([("Q",q,(1,2,11),Fraction(5,13)),("S",sharp,(4,6,6),Fraction(2,5))])
for name,g,ports,_ in pieces:
    h=g.copy()
    h.add_edges_from((-1,v) for v in ports)
    assert nx.check_planarity(h)[0]
    assert all(g.degree(v)+ports.count(v)<=3 for v in ports)

P=list(permutations(range(3)))
def move(s,p):
    z=[0]*8
    for a,x in enumerate(s):
        z[sum(((a>>j)&1)<<i for i,j in enumerate(p))]=x
    return tuple(z)
def canon(s):
    return min(move(s,p) for p in P)

def integer_local(g,ports,d,b,laws):
    ids={v:j for j,v in enumerate(g)}
    var=lambda v,c:1+d*ids[v]+c
    top=d*len(g)
    clauses=[[-var(u,c),-var(v,c)] for u,v in g.edges for c in range(d)]
    for v in g:
        enc=CardEnc.atleast(lits=[var(v,c) for c in range(d)],bound=b,
                            top_id=top,encoding=EncType.seqcounter)
        top=enc.nv
        clauses.extend(enc.clauses)
    with Solver(name='g4',bootstrap_with=clauses) as sl:
        for law in laws:
            t=[a for a,n in enumerate(law) for _ in range(n)]
            assert len(t)==d
            pins=[var(v,c)*(1 if s>>k&1 else -1) for k,v in enumerate(ports) for c,s in enumerate(t)]
            if sl.solve(assumptions=pins):
                yes={x for x in sl.get_model() if x>0}
                sets={v:sum(1<<c for c in [c for c in range(d) if var(v,c) in yes][:b]) for v in g}
                assert all(m.bit_count()==b for m in sets.values())
                assert all(not(sets[u]&sets[v]) for u,v in g.edges)
                assert [sum(((sets[v]>>c)&1)<<k for k,v in enumerate(ports)) for c in range(d)]==t
                return law,sets
    return None

def global_integer(d,b,base,sharp_laws):
    fam=sorted({(False,(move(base,p),)) for p in P} |
               {(True,tuple(sorted(move(s,p) for s in sharp_laws))) for p in P})
    act={(k,p):fam.index((f,tuple(sorted(move(s,p) for s in laws))))
         for k,(f,laws) in enumerate(fam) for p in P}
    moves=[[(u[i],tuple(NB[i].index(u.index(j)) for j in NB[u[i]])) for i in B] for u in permutations(B)]
    def orbit(a):
        res=set()
        for mv in moves:
            t=[0]*4
            for i,(j,p) in enumerate(mv):
                t[j]=act[a[i],p]
            res.add(tuple(t))
        return res
    def equal(k,i,j):
        return fam[k][0] and all(not n or not (((s>>i)^(s>>j))&1)
                                 for s,n in enumerate(fam[k][1][0]))
    seen=set()
    counts=Counter()
    labeled=Counter()
    exceptional=[]
    for a in product(range(len(fam)),repeat=4):
        if a in seen:
            continue
        orb=orbit(a)
        seen.update(orb)
        if any(all(equal(a[i],*(NB[i].index(j) for j in tr if j!=i)) for i in tr)
               for tr in combinations(B,3)):
            status="triangle"
        else:
            laws=[fam[k][1] for k in a]
            support=[[s for s in range(8) if any(z[s] for z in l)] for l in laws]
            T=[t for t in product(*support) if all(
                not ((t[i]>>NB[i].index(j))&(t[j]>>NB[j].index(i))&1) for i,j in edges)]
            L=[(j,s) for j,l in enumerate(laws) for s in l]
            H=[]
            rhs=[]
            for i in B:
                H.append([0]*len(T)+[int(j==i) for j,s in L])
                rhs.append(1)
                for s in support[i]:
                    H.append([int(t[i]==s) for t in T]+[-w[s] if j==i else 0 for j,w in L])
                    rhs.append(0)
            H=np.array(H)
            rhs=np.array(rhs)
            opt=milp(np.zeros(H.shape[1]),integrality=np.ones(H.shape[1]),
                     bounds=Bounds(0,d),constraints=LinearConstraint(H,rhs,rhs),
                     options={'time_limit':2.0})
            if opt.x is not None:
                z=np.rint(opt.x).astype(int)
                assert min(z)>=0 and np.array_equal(H@z,rhs) and sum(z[:len(T)])==d
                status="integer coupling"
            else:
                status="no integer coupling" if opt.status==2 else "solver limit"
                exceptional.append((a,status))
        counts[status]+=1
        labeled[status]+=len(orb)
    print("GLOBAL integer coupling:",(d,b),dict(counts),dict(labeled),"exceptions:",exceptional,flush=True)

for d,b in [(5,2),(8,3),(13,5)]:
    if d==5:
        g,ports=next((g,ports) for name,g,ports,p in pieces if name==(2,3))
        possible=set()
        for a,c in product(combinations(range(5),2),repeat=2):
            t=Counter(int(i<2)+2*int(i in a)+4*int(i in c) for i in range(5))
            possible.add(tuple(t[i] for i in range(8)))
        good={canon(s) for s in possible if integer_local(g,ports,d,b,[s])}
        assert len(good)==1
        base=good.pop()
    else:
        overlap=3*b-d
        base=(0,b-overlap,b-overlap,overlap,b,0,0,0)
    sharp_laws=[(d-2*b+j,b-j,0,0,0,0,b-j,j) for j in range(1+(d!=5))]
    print("templates",d,b,base,sharp_laws,flush=True)
    successes=0
    for name,g,ports,p in pieces:
        if p<Fraction(b,d):
            continue
        menus=([sorted({move(base,k) for k in P})] if name!="S" else [[s] for s in sharp_laws])
        for laws in menus:
            ans=integer_local(g,ports,d,b,laws)
            if ans is None:
                print("local integer template unresolved:",name,laws,flush=True)
                break
            if name in ("Q","S") and d==13:
                print("local certificate",name,"law",ans[0],"masks in sorted vertex order",
                      [ans[1][v] for v in sorted(g)],flush=True)
        else:
            successes+=1
    print("integer-certified local blocks:",successes,"of",sum(p>=Fraction(b,d) for _,_,_,p in pieces),flush=True)
    global_integer(d,b,base,sharp_laws)
```
