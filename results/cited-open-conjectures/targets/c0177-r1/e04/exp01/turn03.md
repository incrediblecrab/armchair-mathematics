```python
import time, itertools, math
from collections import Counter, defaultdict
import networkx as nx
from pysat.solvers import Minisat22

start=time.monotonic()
S=(1,1,2,3)
P=[p for p in itertools.product(*(range(s+1) for s in S)) if p.count(0)==1]
ALL=(1<<len(P))-1
def ids(m): return [i for i in range(len(P)) if m>>i&1]
K=[sum(1<<j for j,q in enumerate(P) if all(x+y+1>s for x,y,s in zip(p,q,S))) for p in P]
def acc(m):
    a=0
    for i in ids(m): a |= K[i]
    return a
def edges(g): return sorted(tuple(sorted(e)) for e in g.edges())
def sub(g,es):
    h=g.copy()
    for r,(a,b) in enumerate(es,len(g)):
        h.remove_edge(a,b); h.add_edges_from(((a,r),(r,b)))
    return h
def g6(g):
    h=nx.Graph(); h.add_nodes_from(range(len(g))); h.add_edges_from(g.edges())
    return nx.to_graph6_bytes(h,header=False).strip().decode()
def ung(s): return nx.from_graph6_bytes(s.encode())
def key(g):
    rows=[]
    for v,d in nx.all_pairs_shortest_path_length(g):
        a=[0]*(1+max(d.values())); b=[0]*len(a)
        for w,i in d.items():
            a[i]+=1; b[i]+=sum(d[u]==i for u in g[w])
        rows.append((tuple(a),tuple(b)))
    return tuple(sorted(rows))
def small():
    by={4:[nx.complete_graph(4)]}
    for n in (6,8,10,12):
        bins=defaultdict(list)
        def add(h):
            b=bins[key(h)]
            if not any(nx.is_isomorphic(h,q) for q in b): b.append(h)
        for g in by[n-2]:
            for e,f in itertools.combinations(edges(g),2):
                h=sub(g,[e,f]); h.add_edge(n-2,n-1); add(h)
            for v in g:
                a,b,c=sorted(g[v]); x,y=n-2,n-1
                h=g.copy(); h.remove_edges_from([(v,b),(v,c)])
                h.add_edges_from([(v,x),(x,y),(y,v),(x,b),(y,c)]); add(h)
        for g in by.get(n-4,[]):
            for a,b in edges(g):
                w,x,y,z=range(n-4,n); h=g.copy(); h.remove_edge(a,b)
                h.add_edges_from([(a,w),(w,x),(w,y),(x,y),(x,z),(y,z),(z,b)]); add(h)
        for i in range(4,(n-2)//2+1,2):
            for g in by[i]:
                for f in by[n-2-i]:
                    for e in edges(g):
                        for t in edges(f):
                            h=nx.disjoint_union(sub(g,[e]),sub(f,[t]))
                            h.add_edge(i,n-1); add(h)
        by[n]=[g for b in bins.values() for g in b]
    assert [len(v) for v in by.values()]==[1,2,5,19,85]
    return [g for gs in by.values() for g in gs]
def var(v,c): return 4*v+c+1
class Query:
    def __init__(self,g):
        self.ds=dict(nx.all_pairs_shortest_path_length(g,cutoff=3)); self.top=4*len(g)
        cnf=[]
        for v,d in self.ds.items():
            vs=[var(v,c) for c in range(4)]
            cnf.append(vs); cnf.extend([-a,-b] for a,b in itertools.combinations(vs,2))
            for w,l in d.items():
                if w>v: cnf.extend([-var(v,c),-var(w,c)] for c,s in enumerate(S) if l<=s)
        self.s=Minisat22(bootstrap_with=cnf); self.ports={}; self.guards={}
    def new(self):
        self.top+=1
        return self.top
    def port(self,r):
        if r not in self.ports:
            tests=[]
            for c,s in enumerate(S):
                for t in range(1,s+1):
                    if t==1: z=-var(r,c)
                    else:
                        z=self.new()
                        xs=[var(v,c) for v,d in self.ds[r].items() if d<t]
                        for x in xs: self.s.add_clause([-z,-x])
                        self.s.add_clause([z]+xs)
                    tests.append((c,t,z))
            self.ports[r]=[[z if p[c]>=t else -z for c,t,z in tests] for p in P]
        return self.ports[r]
    def guard(self,r,a):
        if a==ALL: return []
        if (r,a) not in self.guards:
            z=self.new(); self.guards[r,a]=z
            for j in ids(ALL^a): self.s.add_clause([-z]+[-t for t in self.port(r)[j]])
        return [self.guards[r,a]]
    def mask(self,r,ass=(),lo=0,hi=ALL,full=False):
        assert lo&~hi==0
        m=lo; ps=self.port(r)
        for j in (range(17) if full else (0,1,2,3,4,5,12,13,14,15,16)):
            if (hi^lo)>>j&1 and self.s.solve(assumptions=[*ass,*ps[j]]):
                m|=1<<j
                if not full and j<6: m|=1<<(j+6)
        return m
    def close(self): self.s.delete()
def permutations(g):
    E=edges(g); idx={e:i for i,e in enumerate(E)}
    return [tuple(idx[tuple(sorted((f[a],f[b])))] for a,b in E)
            for f in nx.algorithms.isomorphism.GraphMatcher(g,g).isomorphisms_iter()]
def configs(g,perms,k):
    E=edges(g); seen=set()
    for I in itertools.combinations(range(len(E)),k):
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

graphs=small()
reps={}; selected=[]; hard=[]; pn=0; leafcounts=Counter()
for g in graphs:
    s=g6(g); n=len(g); q=Query(g)
    ok=q.s.solve(); need=not q.s.solve(assumptions=[-var(v,3) for v in g]); q.close()
    if not ok: pn+=1
    if not ok or (need and nx.diameter(g)==3): hard.append(s)
    if n<=8 or not ok or (need and nx.diameter(g)==3): selected.append(s)
    for e in edges(g):
        h=sub(g,[e]); q=Query(h); m=q.mask(n,full=True); q.close(); leafcounts[m]+=1
        if m not in reps or n+1<reps[m][0]: reps[m]=(n+1,(s,(e,),()))
assert pn==1 and len(reps)==70 and sum(leafcounts.values())==1899
seed=dict(reps)
print("Self-contained run. Leaf cores, instances, exact masks:",len(graphs),sum(leafcounts.values()),len(seed),flush=True)
print("D-requiring diameter-three or Petersen cores:",hard,flush=True)
print("Internal library by order:",dict(Counter(len(ung(s)) for s in selected)),flush=True)

def recipe(tree):
    s,es,kids=tree
    g=ung(s); n=len(g); h=sub(g,es)
    for i,kid in enumerate(kids,1):
        f,t=recipe(kid); off=len(h); h=nx.disjoint_union(h,f); h.add_edge(n+i,off+t)
    return h,n
def pairs(rep):
    return [(m,n) for m in sorted(rep) for n in sorted(rep) if m<=n and not(acc(m)&n)]
def alphabet(rep): return tuple(sorted(set(acc(m) for m in rep)))
def context_plan(alpha,b):
    contexts=list(itertools.product(alpha,repeat=b))
    bot=ALL
    for a in alpha: bot &= a
    tests=list(dict.fromkeys([(ALL,)*b,(bot,)*b]+sorted(contexts,key=lambda x:sum(a.bit_count() for a in x))))
    plan=[]
    for i,x in enumerate(tests):
        lower=[j for j,z in enumerate(tests[:i]) if all(t&u==t for t,u in zip(z,x))]
        upper=[j for j,z in enumerate(tests[:i]) if all(t&u==u for t,u in zip(z,x))]
        plan.append((x,lower,upper))
    return plan,[(tests.index(x),x) for x in contexts]
def round_(cores,rep):
    child={}
    for m,(n,tree) in rep.items():
        a=acc(m)
        if a not in child or n<child[a][0]: child[a]=(n,tree)
    result=dict(rep); alpha=alphabet(rep)
    plans={k:context_plan(alpha,k-1) for k in (2,3)}
    counts=Counter(); nconfigs=Counter(); outputs={2:set(),3:set()}
    for cg,s in enumerate(cores):
        g=ung(s); n=len(g); perm=permutations(g)
        for k in (2,3):
            plan,real=plans[k]; wsum=0
            for es,roots in configs(g,perm,k):
                q=Query(sub(g,es))
                for j,weight in roots:
                    counts[k]+=weight; wsum+=weight; nconfigs[k]+=1
                    others=[n+i for i in range(k) if i!=j]
                    oe=(es[j],)+tuple(e for i,e in enumerate(es) if i!=j)
                    vals=[]
                    for x,lower,upper in plan:
                        lo=0; hi=ALL
                        for z in lower: lo |= vals[z]
                        for z in upper: hi &= vals[z]
                        if lo==hi: vals.append(lo); continue
                        ass=[]
                        for r,a in zip(others,x): ass.extend(q.guard(r,a))
                        vals.append(q.mask(n+j,ass,lo,hi))
                    for z,x in real:
                        m=vals[z]; outputs[k].add(m)
                        order=n+k+sum(child[a][0] for a in x)
                        if m not in result or order<result[m][0]:
                            result[m]=(order,(s,oe,tuple(child[a][1] for a in x)))
                q.close()
            assert wsum==k*math.comb(g.number_of_edges(),k)
        if (cg+1)%10==0:
            print("Processed",cg+1,"cores; elapsed",round(time.monotonic()-start,1),flush=True)
    return result,counts,nconfigs,outputs

def summary(rep):
    print("exclusions / exact mask count / smallest realizing order:",
          [(ids(ALL^a),sum(acc(m)==a for m in rep),min(rep[m][0] for m in rep if acc(m)==a)) for a in alphabet(rep)],flush=True)
    print("Bad mask pairs:",pairs(rep)[:10],flush=True)

for depth in range(1,6):
    before=set(reps); oldalpha=alphabet(reps)
    reps,counts,nconfigs,out=round_(selected,reps)
    print("Depth",depth,"rooted placements",dict(counts),"symmetry reps",dict(nconfigs),
          "output exact mask counts per arity",{k:len(v) for k,v in out.items()},
          "total distinct exact masks",len(reps),"new",len(set(reps)-before),flush=True)
    summary(reps)
    for a in alphabet(reps):
        if a not in oldalpha:
            m=min((m for m in reps if acc(m)==a),key=lambda m:reps[m][0])
            print("New behavior",a,"smallest tree",reps[m],flush=True)
    if pairs(reps) or alphabet(reps)==oldalpha: break
for m in set(reps)-set(seed):
    h,r=recipe(reps[m][1]); q=Query(h); direct=q.mask(r,full=True); q.close()
    assert len(h)==reps[m][0] and direct==m,(m,direct,reps[m])
print("New masks independently matched by original-graph CNF:",len(set(reps)-set(seed)),flush=True)
if pairs(reps):
    m,n=pairs(reps)[0]
    h,r=recipe(reps[m][1]); f,t=recipe(reps[n][1]); J=nx.disjoint_union(h,f); J.add_edge(r,len(h)+t)
    q=Query(J); print("Joined graph6",g6(J),"SAT",q.s.solve(),"recipes",reps[m],reps[n]); q.close()
else:
    m=min(reps,key=lambda m:(acc(m).bit_count(),m.bit_count(),reps[m][0]))
    print("Most restrictive example:",reps[m],"profiles",ids(m),"opposite exclusions",ids(ALL^acc(m)))
    print("Pair types including self:",math.comb(len(reps)+1,2),"stable acceptance alphabet:",alphabet(reps)==oldalpha)
print("Elapsed",round(time.monotonic()-start,2))
```
