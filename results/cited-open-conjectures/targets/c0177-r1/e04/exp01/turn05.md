```python
import itertools as it, math, time
from collections import Counter, defaultdict
import networkx as nx
from pysat.solvers import Minisat22, Glucose3

start=time.monotonic()
S=(1,1,2,3)
P=[p for p in it.product(*(range(s+1) for s in S)) if p.count(0)==1]
ALL=(1<<len(P))-1
def ids(m): return [i for i in range(len(P)) if m>>i&1]
K=[sum(1<<j for j,q in enumerate(P) if all(x+y+1>s for x,y,s in zip(p,q,S))) for p in P]
def accept(m):
    a=0
    for i in ids(m): a |= K[i]
    return a

seeds=set(map(int,'''455 1755 2015 3575 3900 4030 4095 8126 8191 8647 11702 11767 12287 16318 16383 18854 19764 25811 26331 27696 27956 28086 28151 28216 28606 28671 32312 32702 32767 34783 36863 42975 44470 45055 47071 49086 49151 56303 60919 61374 61439 63455 65470 65535 69566 69631 73727 75418 75483 77498 77563 77758 77823 81594 81854 81919 87641 87771 88941 89656 89721 91282 91867 92062 92647 93232 93362 93622 93752 94012 94142 94207 95053 95183 95898 95963 96158 96223 97133 97263 97848 97978 98043 98108 98173 98238 98303 100319 102334 102399 105325 106495 107991 110006 110071 110526 110591 112607 114557 114622 114687 117223 118198 118588 118783 121709 121839 122749 122879 124375 124830 126390 126455 126910 126975 127951 128926 128991 129966 130031 130876 130941 131006 131071'''.split()))
seed_wit={1755:('ENqg',(0,3)),26331:('GFQkRC',(0,5)),8647:('KJ?kcS?QK@?d',(4,7)),95183:('KJ?g_UC_kAH@',(4,7)),77563:('C~',(0,1))}
def ung(s): return nx.from_graph6_bytes(s.encode())
def edges(g): return sorted(tuple(sorted(e)) for e in g.edges())
def sub(g,es):
    h=g.copy()
    for r,(u,v) in enumerate(es,len(g)):
        h.remove_edge(u,v); h.add_edges_from(((u,r),(v,r)))
    return h
def g6(g):
    h=nx.Graph(); h.add_nodes_from(range(len(g))); h.add_edges_from(g.edges())
    return nx.to_graph6_bytes(h,header=False).strip().decode()
def key(g):
    rows=[]
    for _,d in nx.all_pairs_shortest_path_length(g):
        a=[0]*(1+max(d.values())); b=[0]*len(a)
        for v,i in d.items():
            a[i]+=1; b[i]+=sum(d[u]==i for u in g[v])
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
            for e,f in it.combinations(edges(g),2):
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
    assert list(map(len,by.values()))==[1,2,5,19,85]
    return [g6(g) for gs in by.values() for g in gs]
hard_large='''MBOg_SC_kAG@_GG@_
MB?g_U?_kAK@Q?@G_
MAOg_UC_k?K@K??Q_
MBOg_AC_kAK@AO?o_
M@Og_UC_cAI@W??K_
MBOg_S?_kA?d_GW?_
MBOgcSC?k@C@_CO@_
MAOgcSC_g@K@_AK?_
MBOgcS?_k@C@O@@G_
MBOgCUC?g?k@_AC__
MAOgcUC?c?k@K??K_
MBOGcUCGK?GBH??a_
M@OKcSCWK@C@S?@@_
M@OkcS?WK@?DS?@@_
MJ?ccC?QK@?dB?AO_
OAOg_SC_kA?C_@W?e???X
O@Og_SC_cAK@_GC?g?G@`
O@Og_UC_GAC@_AS?g?_C`
O@Og_UC?cAA@_CW?g?_@`'''.split()

def X(v,c): return 4*v+c+1
def orig_cnf(g):
    rows=[]; ds=dict(nx.all_pairs_shortest_path_length(g,cutoff=3))
    for v,d in ds.items():
        vs=[X(v,c) for c in range(4)]
        rows.append(vs); rows.extend([-a,-b] for a,b in it.combinations(vs,2))
        for w,l in d.items():
            if w>v:
                rows.extend([-X(v,c),-X(w,c)] for c,s in enumerate(S) if l<=s)
    return rows,ds
class Query:
    def __init__(self,g):
        cnf,self.ds=orig_cnf(g)
        self.s=Minisat22(bootstrap_with=cnf); self.top=4*len(g)
        self.pts={}; self.guards={}
    def new(self):
        self.top+=1
        return self.top
    def port(self,r):
        if r not in self.pts:
            bits=[]
            for c,s in enumerate(S):
                for t in range(1,s+1):
                    if t==1: z=-X(r,c)
                    else:
                        z=self.new()
                        vs=[X(v,c) for v,d in self.ds[r].items() if d<t]
                        self.s.append_formula([[-z,-v] for v in vs]+[[z]+vs])
                    bits.append((c,t,z))
            self.pts[r]=[[z if p[c]>=t else -z for c,t,z in bits] for p in P]
        return self.pts[r]
    def guard(self,r,a):
        if a==ALL: return ()
        if (r,a) not in self.guards:
            z=self.new(); self.guards[r,a]=z; ps=self.port(r)
            for i in ids(ALL^a): self.s.add_clause([-z]+[-t for t in ps[i]])
        return (self.guards[r,a],)
    def mask(self,r,ass,lo,hi):
        assert lo&~hi==0
        m=lo; ps=self.port(r)
        for i in (0,1,2,3,4,5,12,13,14,15,16):
            if (hi^lo)>>i&1 and self.s.solve(assumptions=ass+ps[i]):
                m |= 1<<i
                if i<6: m |= 1<<(i+6)
        return m
def configure(g,k,perms):
    es=edges(g); seen=set()
    for I in it.combinations(range(len(es)),k):
        if I in seen: continue
        orb=set(); stab=[]
        for f in perms:
            J=tuple(sorted(f[i] for i in I)); orb.add(J)
            if I==J: stab.append(f)
        seen.update(orb); used=set(); roots=[]
        for j,i in enumerate(I):
            if i not in used:
                ts={f[i] for f in stab}; used.update(ts)
                roots.append((j,len(orb)*len(ts)))
        yield tuple(es[i] for i in I),roots
def schedule(alpha,b):
    real=list(it.product(alpha,repeat=b))
    bot=ALL
    for a in alpha: bot &= a
    tests=list(dict.fromkeys([(ALL,)*b,(bot,)*b]+sorted(real,key=lambda x:sum(a.bit_count() for a in x))))
    plan=[]
    for i,x in enumerate(tests):
        L=[j for j,z in enumerate(tests[:i]) if all(t&u==t for t,u in zip(z,x))]
        U=[j for j,z in enumerate(tests[:i]) if all(t&u==u for t,u in zip(z,x))]
        plan.append((x,L,U))
    return plan,[(tests.index(x),x) for x in real]

def rebuild(tree):
    s,es,kids=tree; g=ung(s); n=len(g); h=sub(g,es)
    for i,kid in enumerate(kids,1):
        q,r=rebuild(kid); off=len(h)
        h=nx.disjoint_union(h,q); h.add_edge(n+i,off+r)
    return h,n

# Independent profile test: no threshold variables, one direct distance CNF
# per profile, forbidding smaller distances and requiring equality if uncapped.
def direct(g,r):
    cnf,ds=orig_cnf(g); ans=0
    for i,p in enumerate(P):
        extra=[]
        for c,(v,s) in enumerate(zip(p,S)):
            extra.extend([-X(w,c)] for w,d in ds[r].items() if d<v)
            if v<s: extra.append([X(w,c) for w,d in ds[r].items() if d==v])
        with Glucose3(bootstrap_with=cnf+extra) as q:
            if q.solve(): ans |= 1<<i
    return ans

cores=small()+hard_large
assert len(cores)==len(set(cores))==131 and len(seeds)==124
reps={m:(len(ung(s))+1,(s,(e,),())) for m,(s,e) in seed_wit.items()}
for m,(_,tree) in reps.items(): assert direct(*rebuild(tree))==m
alpha0=set(map(accept,seeds)); assert alpha0==set(map(accept,reps))
for s in hard_large:
    g=ung(s); assert nx.diameter(g)==3
    with Glucose3(bootstrap_with=orig_cnf(g)[0]) as q:
        assert q.solve() and not q.solve(assumptions=[-X(v,3) for v in g])
allm=set(seeds)
print("Internal cores by order",Counter(len(ung(s)) for s in cores),"leaf alphabet",sorted(alpha0),flush=True)
for depth in range(1,5):
    old=set(allm)
    child={}
    for m,(n,tree) in reps.items():
        a=accept(m)
        if a not in child or n<child[a][0]: child[a]=(n,tree)
    alpha=tuple(sorted(child))
    plans={k:schedule(alpha,k-1) for k in (2,3)}
    counts=Counter(); orbits=Counter(); out={2:set(),3:set()}
    for cg,s in enumerate(cores,1):
        g=ung(s); n=len(g); es=edges(g); ix={e:i for i,e in enumerate(es)}
        perms=[tuple(ix[tuple(sorted((f[u],f[v])))] for u,v in es)
               for f in nx.algorithms.isomorphism.GraphMatcher(g,g).isomorphisms_iter()]
        for k in (2,3):
            plan,real=plans[k]; wsum=0
            for placement,roots in configure(g,k,perms):
                q=Query(sub(g,placement))
                for j,weight in roots:
                    counts[k]+=weight; orbits[k]+=1; wsum+=weight
                    others=[n+i for i in range(k) if i!=j]
                    oe=(placement[j],)+tuple(e for i,e in enumerate(placement) if i!=j)
                    vals=[]
                    for x,lower,upper in plan:
                        lo=0; hi=ALL
                        for z in lower: lo |= vals[z]
                        for z in upper: hi &= vals[z]
                        if lo==hi: vals.append(lo); continue
                        ass=[v for r,a in zip(others,x) for v in q.guard(r,a)]
                        vals.append(q.mask(n+j,ass,lo,hi))
                    for z,x in real:
                        m=vals[z]; out[k].add(m); allm.add(m)
                        order=n+k+sum(child[a][0] for a in x)
                        if m not in reps or order<reps[m][0]:
                            reps[m]=(order,(s,oe,tuple(child[a][1] for a in x)))
                q.s.delete()
            assert wsum==k*math.comb(len(es),k)
        if cg%32==0: print("Processed",cg,"elapsed",round(time.monotonic()-start,1),flush=True)
    alphabet=set(map(accept,allm))
    bad=[(m,n) for m in sorted(allm) for n in sorted(allm) if n>=m and not accept(m)&n]
    print("Depth",depth,"placements",dict(counts),"orbits",dict(orbits),"output masks",{k:len(v) for k,v in out.items()},
          "union",len(allm),"new",len(allm-old),"new acceptance",sorted(alphabet-set(alpha)),
          "incompatible types",len(bad),"total unordered",math.comb(len(allm)+1,2),flush=True)
    if bad:
        m,n=bad[0]
        u=next(j for j in reps if accept(j)==accept(m)); v=next(j for j in reps if accept(j)==accept(n))
        h,r=rebuild(reps[u][1]); f,t=rebuild(reps[v][1])
        G=nx.disjoint_union(h,f); G.add_edge(r,len(h)+t)
        with Glucose3(bootstrap_with=orig_cnf(G)[0],with_proof=True) as q:
            assert not q.solve()
            print("Joined UNSAT",g6(G),"recipes",reps[u],reps[v],"proof lines",len(q.get_proof()),flush=True)
        break
    if alphabet==set(alpha): break
for m in sorted(allm-seeds):
    h,r=rebuild(reps[m][1])
    assert len(h)==reps[m][0] and direct(h,r)==m
print("Direct original-graph checks of every new mask:",len(allm-seeds))
print("Exclusions versus number of exact types:",[(ids(ALL^a),sum(accept(m)==a for m in allm)) for a in sorted(set(map(accept,allm)))])
clearance=Counter(max([P[i][3] for i in ids(m) if P[i][0]==0],default=-1) for m in allm)
print("Greatest attained D-clearance with root A, by exact type:",dict(clearance))
print("Masks lacking A root with no adjacent D:",sorted(m for m in allm if not any(P[i][0]==0 and P[i][3]>=2 for i in ids(m))))
print("Elapsed",round(time.monotonic()-start,1))
```
