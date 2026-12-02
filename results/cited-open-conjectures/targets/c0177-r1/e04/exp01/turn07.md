```python
import itertools as it, math, time
from collections import Counter
import networkx as nx
from pysat.solvers import Minisat22, Glucose3

start=time.monotonic()
S=(1,1,2,3)
P=[p for p in it.product(*(range(s+1) for s in S)) if p.count(0)==1]
ALL=(1<<17)-1
def ids(m): return [i for i in range(17) if m>>i&1]
K=[sum(1<<j for j,q in enumerate(P) if all(x+y+1>s for x,y,s in zip(p,q,S))) for p in P]
def accept(m):
    a=0
    for i in ids(m): a|=K[i]
    return a
def ung(s): return nx.from_graph6_bytes(s.encode())
def edges(g): return sorted(tuple(sorted(e)) for e in g.edges())
def sub(g,es):
    h=g.copy()
    for r,(v,w) in enumerate(es,len(g)):
        h.remove_edge(v,w); h.add_edges_from(((r,v),(r,w)))
    return h
def build(tree):
    s,es,kids=tree; g=ung(s); n=len(g); h=sub(g,es)
    for i,kid in enumerate(kids,1):
        f,t=build(kid); off=len(h); h=nx.disjoint_union(h,f); h.add_edge(n+i,off+t)
    return h,n
def g6(g):
    h=nx.Graph(); h.add_nodes_from(range(len(g))); h.add_edges_from(g.edges())
    return nx.to_graph6_bytes(h,header=False).strip().decode()
def X(v,c): return 4*v+c+1
def formula(g):
    ds=dict(nx.all_pairs_shortest_path_length(g,cutoff=3)); clauses=[]
    for v,row in ds.items():
        vs=[X(v,c) for c in range(4)]; clauses.append(vs)
        clauses.extend([-a,-b] for a,b in it.combinations(vs,2))
        for w,d in row.items():
            if w>v: clauses.extend([-vs[c],-X(w,c)] for c,s in enumerate(S) if d<=s)
    return clauses,ds
def direct(g,r):
    base,ds=formula(g); m=0
    for i,p in enumerate(P):
        extra=[]
        for c,(v,s) in enumerate(zip(p,S)):
            extra.extend([-X(w,c)] for w,d in ds[r].items() if d<v)
            if v<s: extra.append([X(w,c) for w,d in ds[r].items() if d==v])
        with Glucose3(bootstrap_with=base+extra) as q:
            if q.solve(): m|=1<<i
    return m

leafC=('KJ?kcS?QK@?d',((4,7),),())
leafD=('ENqg',((0,3),),())
forced=('KIOgcUC_`_?F',((0,9),(1,2)),(leafC,))
minreps={accept(8647):leafC,accept(1755):leafD,accept(94728):forced}
mins=tuple(sorted(minreps)); bottom=ALL
for a,t in minreps.items():
    assert accept(direct(*build(t)))==a
    bottom &= a
assert ids(bottom)==[1,2,3,4,5,7,8,9,10,11]
def good(m):
    a=accept(m)
    return bool(m&bottom) and any((a&b)==b for b in mins)
print("Minimal child behaviours",mins,"common admissible profiles",ids(bottom),flush=True)

# The 27-vertex near miss: test the entire root-colour relation after a self-join.
F,r=build(forced); G=nx.disjoint_union(F,F); t=r+len(F); G.add_edge(r,t)
assert nx.is_connected(G) and all(d==3 for _,d in G.degree())
mat=[]; witness=None
with Glucose3(bootstrap_with=formula(G)[0]) as q:
    for c in range(4):
        row=[]
        for d in range(4):
            sat=q.solve(assumptions=[X(r,c),X(t,d)]); row.append(int(sat))
            if sat and witness is None:
                model=set(q.get_model())
                w=''.join('ABCD'[next(i for i in range(4) if X(v,i) in model)] for v in range(len(G)))
                dists=dict(nx.all_pairs_shortest_path_length(G))
                assert all(dists[v][u]>S['ABCD'.index(w[v])] for v,u in it.combinations(range(len(G)),2) if w[v]==w[u])
                witness=w
        mat.append(row)
assert all(mat[c][d]==int(any((K[i]>>j)&1 for i in ids(94728) for j in ids(94728) if P[i][c]==0 and P[j][d]==0)) for c in range(4) for d in range(4))
print("Self-join order",len(G),"roots",r,t,"root-colour matrix",mat,"BFS-checked witness",witness,flush=True)

class Query:
    def __init__(self,g):
        base,self.ds=formula(g); self.s=Minisat22(bootstrap_with=base)
        self.top=4*len(g); self.ports={}; self.guards={}
    def new(self):
        self.top+=1
        return self.top
    def port(self,r):
        if r not in self.ports:
            tests=[]
            for c,s in enumerate(S):
                for t in range(1,s+1):
                    if t==1: z=-X(r,c)
                    else:
                        z=self.new()
                        vs=[X(w,c) for w,d in self.ds[r].items() if d<t]
                        self.s.append_formula([[-z,-v] for v in vs]+[[z]+vs])
                    tests.append((c,t,z))
            self.ports[r]=[[z if p[c]>=t else -z for c,t,z in tests] for p in P]
        return self.ports[r]
    def guard(self,r,a):
        if (r,a) not in self.guards:
            z=self.new(); self.guards[r,a]=z; ps=self.port(r)
            for i in ids(ALL^a): self.s.add_clause([-z]+[-v for v in ps[i]])
        return self.guards[r,a]
    def mask(self,r,ass,lo=0):
        m=lo; ps=self.port(r)
        for i in (0,1,2,3,4,5,12,13,14,15,16):
            if not (m>>i)&1 and self.s.solve(assumptions=ass+ps[i]):
                m |= 1<<i
                if i<6: m |= 1<<(i+6)
        return m
def orbits(g,k):
    E=edges(g); index={e:i for i,e in enumerate(E)}
    perms=[tuple(index[tuple(sorted((f[u],f[v])))] for u,v in E)
           for f in nx.algorithms.isomorphism.GraphMatcher(g,g).isomorphisms_iter()]
    seen=set()
    for I in it.combinations(range(len(E)),k):
        if I in seen: continue
        orb=set(); stab=[]
        for f in perms:
            J=tuple(sorted(f[i] for i in I)); orb.add(J)
            if J==I: stab.append(f)
        seen.update(orb); used=set(); roots=[]
        for j,i in enumerate(I):
            if i not in used:
                ts={f[i] for f in stab}; used.update(ts)
                roots.append((j,len(orb)*len(ts)))
        yield tuple(E[i] for i in I),roots

# Give selected hard blocks an additional one or two child bridges. All
# subdivision edges remain distinct. Independent child quantifiers are valid
# since two different subdivision vertices have central distance at least two.
# For pruning only, restrict unspecialised ports to the intersection of the
# three minimal child acceptance sets. Widening these domains can only add
# WHOLE root profiles. A successful lower bound therefore covers every choice.
selected=['C~','ENqg','GFQkRC','IFOkPECOW','KJ?kcS?QK@?d','KIOgcUC_`_?F','KJ?g_UC_kAH@']
newreps={}; failed=Counter(); finished=[]
for k in (4,5):
    totals=Counter()
    for s in selected:
        g=ung(s); n=len(g); tally=Counter()
        for es,roots in orbits(g,k):
            q=Query(sub(g,es))
            for j,weight in roots:
                others=[n+i for i in range(k) if i!=j]
                ordered=(es[j],)+tuple(e for i,e in enumerate(es) if i!=j)
                tally["placements"]+=weight; tally["orbits"]+=1
                def check(prefix,lo):
                    ctx=prefix+(bottom,)*(len(others)-len(prefix))
                    mask=q.mask(n+j,[q.guard(v,a) for v,a in zip(others,ctx)],lo)
                    tally["exact_queries"]+=1
                    if good(mask): return
                    if len(prefix)<len(others):
                        if not prefix: tally["needed_real_children"]+=1
                        for a in mins: check(prefix+(a,),mask)
                        return
                    failed[mask]+=weight
                    if mask in newreps: return
                    tree=(s,ordered,tuple(minreps[a] for a in prefix))
                    h,r=build(tree)
                    assert direct(h,r)==mask
                    newreps[mask]=tree
                    print("Outside invariant: order",len(h),"mask",mask,"acceptance",accept(mask),
                          "profiles",[P[i] for i in ids(mask)],"recipe",tree,flush=True)
                check((),0)
            q.s.delete()
        assert tally["placements"]==k*math.comb(g.number_of_edges(),k)
        totals.update(tally); finished.append((s,k,dict(tally)))
        print("k",k,"core",s,"placements",tally["placements"],"needed real children",tally["needed_real_children"],
              "new failures so far",len(failed),"elapsed",round(time.monotonic()-start,1),flush=True)
        if time.monotonic()-start>235: break
    print("k totals",k,dict(totals),flush=True)
    if time.monotonic()-start>235: break

pool=list(minreps.values())+list(newreps.values())
pool=[(t,direct(*build(t))) for t in pool]
for (ta,a),(tb,b) in it.combinations_with_replacement(pool,2):
    if not accept(a)&b:
        H,r=build(ta); J,t=build(tb); U=nx.disjoint_union(H,J); U.add_edge(r,len(H)+t)
        clauses=formula(U)[0]
        with Glucose3(bootstrap_with=clauses,with_proof=True) as q:
            assert not q.solve()
            print("INCOMPATIBLE: graph6",g6(U),"clauses",len(clauses),"proof length",len(q.get_proof()),"recipes",ta,tb,flush=True)
        break
else:
    print("No incompatible pair. Outside-invariant exact masks and counts:",dict(failed),flush=True)
print("Completed core/arity combinations",len(finished),"elapsed",round(time.monotonic()-start,1))
```
