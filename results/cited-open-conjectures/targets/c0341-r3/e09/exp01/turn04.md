```python
import itertools as it
import time
from collections import Counter
import networkx as nx
from pysat.solvers import Solver

G = nx.icosahedral_graph()
E = sorted(tuple(sorted(e)) for e in G.edges())
ix = {e:i for i,e in enumerate(E)}
def ei(a,b): return ix[tuple(sorted((a,b)))]
A = [tuple(ei(f[u],f[v]) for u,v in E)
     for f in nx.isomorphism.GraphMatcher(G,G).isomorphisms_iter()]
def canon(U): return min(tuple(sorted(f[i] for i in U)) for f in A)
def units(U):
    g=nx.Graph()
    g.add_nodes_from(G)
    g.add_edges_from(E[i] for i in U)
    if not nx.is_bipartite(g): return None
    part=nx.bipartite.color(g)
    comp={v:min(S) for S in nx.connected_components(g) for v in S}
    return comp,part

# In the complementary-pair slice a unit component is a single cut bit,
# up to the relative signs forced by its edges. A nonunit edge has
# allowable cut distance [p-1,p] in mass 3. Between distinct components
# one may intersect these intervals with [1,2]: incompatibility then
# requires just two edges forcing opposite ends of this interval.
# Otherwise the signed cycle inequalities on the simple planar quotient
# all hold (each term is at least 1). Within a component the distance
# is already 0 or 3. These are all the obstructions, including chords.
def obstacles(U,cp):
    U=set(U); comp,part=cp
    singles=[]; groups={}
    for i,(u,v) in enumerate(E):
        if i in U: continue
        a,b=comp[u],comp[v]; flip=part[u]^part[v]
        if a==b:
            for x in (1,2,3):
                if not x-1<=3*flip<=x: singles.append(((i,x),))
        else:
            groups.setdefault(tuple(sorted((a,b))),[]).append((i,flip))
    out=list(singles)
    for es in groups.values():
        for (i,f),(j,g) in it.combinations(es,2):
            for x in (1,3):
                y=x if f!=g else 4-x
                out.append(((i,x),(j,y)))
    return out

def induced(s,path):
    for v in G[path[-1]]:
        if v<=s or v in path or any(v in G[w] for w in path[1:-1]): continue
        q=path+[v]
        if len(q)>=3 and v in G[s]:
            if q[1]<v: yield tuple(ei(a,b) for a,b in zip(q,q[1:]+q[:1]))
        else: yield from induced(s,q)
C=sorted(c for v in G for c in induced(v,[v]))
def patterns(n,t):
    out=set()
    for div in it.combinations(range(1,t),n-1):
        a=(0,)+div+(t,)
        lens=[y-x for x,y in zip(a,a[1:])]
        if max(lens)<=8: out.add(tuple((9-x)//2 if x%2 else x//2 for x in lens))
    return out
BAD={n:set().union(*(patterns(n,t) for t in (3,5,7) if t>=n)) for n in set(map(len,C))}
TIGHT={n:patterns(n,9)-BAD[n] for n in BAD}
def valid(p):
    return min(p)>=1 and max(p)<=4 and all(tuple(p[i] for i in c) not in BAD[len(c)] for c in C)
def var(i,x): return 3*i+x

class Engine:
    def conj(self,vs):
        key=tuple(sorted(vs))
        if len(key)==1: return key[0]
        if key not in self.ws:
            self.n+=1; self.ws[key]=self.n
            for v in key: self.s.add_clause([-self.n,v])
        return self.ws[key]
    def __init__(self,U,obs):
        self.U=U=frozenset(U); self.ws={}; self.n=90
        self.s=Solver(name="g4"); add=self.s.add_clause
        for i in range(30):
            if i not in U:
                vs=[var(i,x) for x in (1,2,3)]; add(vs)
                for x,y in it.combinations(vs,2): add([-x,-y])
        why=[[] for _ in E]
        for c in C:
            for qs,tight in ((BAD[len(c)],False),(TIGHT[len(c)],True)):
                for q in sorted(qs):
                    if any((i in U)!=(x==4) for i,x in zip(c,q)): continue
                    vs=[var(i,x) for i,x in zip(c,q) if i not in U]
                    if not tight: add([-v for v in vs]); continue
                    r=[i for i,x in zip(c,q) if x in (2,3)]
                    if r:
                        z=self.conj(vs)
                        for i in r: why[i].append(z)
        for i in range(30):
            if i not in U: add([var(i,1)]+why[i])
        add([self.conj([var(i,x) for i,x in r]) for r in obs])
        for a in A:
            if {a[i] for i in U}!=U: continue
            pref=[]
            for i,j in enumerate(a):
                if i==j or i in U: continue
                for x,y in ((2,1),(3,1),(3,2)): add(pref+[-var(i,x),-var(j,y)])
                self.n+=1
                for x in (1,2,3): add(pref+[-var(i,x),-var(j,x),self.n])
                pref=[-self.n]
    def profile(self):
        pos=set(self.s.get_model())
        return tuple(4 if i in self.U else next(x for x in (1,2,3) if var(i,x) in pos) for i in range(30))
    def cutmove(self,i,j,d):
        reasons=set()
        for c in C:
            if i not in c and j not in c: continue
            for b in BAD[len(c)]:
                for sgn in (-1,1):
                    q=tuple(x-sgn*((k==i)+d*(k==j)) for k,x in zip(c,b))
                    if all((x==4 if k in self.U else 1<=x<=3) and
                           (k not in (i,j) or x in (2,3)) for k,x in zip(c,q)):
                        reasons.add(self.conj([var(k,x) for k,x in zip(c,q) if k not in self.U]))
        self.s.add_clause([var(i,1),var(j,1)]+sorted(reasons))

def move(p):
    sig=[0]*30
    for j,c in enumerate(C):
        if tuple(p[i] for i in c) in TIGHT[len(c)]:
            for i in c: sig[i]|=1<<j
    mid=[i for i,x in enumerate(p) if x in (2,3)]
    assert all(sig[i] for i in mid)
    for i,j in it.combinations(mid,2):
        if sig[i]!=sig[j]: continue
        for sign in (-1,1):
            q=list(p); q[i]+=1; q[j]+=sign
            if valid(q):
                q[i]-=2; q[j]-=2*sign
                if valid(q): return i,j,sign

M=[m for m in range(128) if m.bit_count()==3]
ALL=(1<<35)-1
R={x:[sum(1<<j for j,b in enumerate(M) if x-1<=3-(a&b).bit_count()<=x)
      for a in M] for x in range(1,5)}
def coloring(p,prefer):
    adj=[[] for _ in G]
    for (u,v),x in zip(E,p):
        # Prefer middle distances: an unpinned edge at distance 1 or 2
        # certifies two possible nonunit labels instead of just one.
        row=R[x] if not prefer or x in (2,4) else [
            r & R[2][j] for j,r in enumerate(R[x])]
        adj[u].append((v,row)); adj[v].append((u,row))
    def dfs(dom,todo):
        if not todo: return tuple(M[x.bit_length()-1] for x in dom)
        u=min(todo,key=lambda v:dom[v].bit_count())
        rest=todo-{u}; cand=dom[u]
        while cand:
            b=cand&-cand; cand-=b; j=b.bit_length()-1
            q=dom.copy(); q[u]=b
            for v,row in adj[u]:
                q[v]&=row[j]
                if not q[v]: break
            else:
                sol=dfs(q,rest)
                if sol is not None: return sol
    dom=[ALL]*12; dom[0]=1
    return dfs(dom,set(range(12)))

STARS=[frozenset(s) for s in it.combinations(range(12),3) if not G.subgraph(s).number_of_edges()]
inc=[[i for i,e in enumerate(E) if u in e] for u in range(12)]
def block(H,p,m):
    ds=[3-(m[u]&m[v]).bit_count() for u,v in E]
    assert all(x-1<=d<=x for x,d in zip(p,ds)) and all(z in M for z in m)
    F=[]
    for u in range(12):
        fam=set()
        for z in M:
            bad=[]
            for i in inc[u]:
                a,b=E[i]; v=a^b^u; d=3-(z&m[v]).bit_count()
                if i in H.U:
                    if d!=3: break
                else:
                    bad.extend(var(i,x) for x in (1,2,3) if not x-1<=d<=x)
            else: fam.add(tuple(sorted(bad)))
        F.append(fam)
    S=max(STARS,key=lambda S:sum(len(F[u]) for u in S))
    clause=[var(i,x) for i,(u,v) in enumerate(E) if u not in S and v not in S and i not in H.U
            for x in (1,2,3) if not x-1<=ds[i]<=x]
    for u in sorted(S):
        H.n+=1; f=H.n
        for c in sorted(F[u]): H.s.add_clause([-f]+list(c))
        clause.append(f)
    H.s.add_clause(clause)

t0=time.monotonic()
us=[()]
for _ in range(4):
    us=sorted({canon(u+(i,)) for u in us for i in range(30) if i not in u})
pool=[u for u in us if units(u)]
# Initial SAT screening is inexpensive; exhaust all easy skeletons before
# spending the time budget on the classes needing actual mask certificates.
hard=[]; impossible=0
for U in pool:
    obs=obstacles(U,units(U))
    H=Engine(U,obs)
    if H.s.solve(): hard.append(U)
    else: impossible+=1
    H.s.delete()
print("4 units: skeleton orbits",len(us),"bipartite",len(pool),
      "complement-or-not-tight sufficient",impossible,"remaining",len(hard),flush=True)

# Cost-stratified deterministic batch, so hard classes do not starve others.
tot=Counter(); done=[]; leftover=[]; failure=None
for idx,U in enumerate(hard):
    if time.monotonic()-t0>235: break
    H=Engine(U,obstacles(U,units(U))); t=time.monotonic()
    stats=Counter()
    while time.monotonic()-t<9 and time.monotonic()-t0<238:
        if not H.s.solve():
            done.append(U); break
        p=H.profile(); assert valid(p)
        mv=move(p)
        if mv:
            stats["two_edge_cuts"]+=1; H.cutmove(*mv); continue
        # The preferred-domain test is only a heuristic; always fall back
        # to the full 35-mask domains before reporting an unscaled failure.
        m=coloring(p,True)
        if m is None: m=coloring(p,False)
        if m is None:
            failure=(U,''.join(map(str,p))); break
        stats["certified_templates"]+=1; block(H,p,m)
    else: leftover.append(U)
    H.s.delete(); tot.update(stats)
    if (idx+1)%10==0 or failure:
        print("visited",idx+1,"discharged",len(done),dict(tot),"elapsed",round(time.monotonic()-t0,1),flush=True)
    if failure: break
print("discharged hard skeletons",done)
print("visited but incomplete",leftover,"first unvisited",hard[idx+1:idx+2] if idx+1==len(done)+len(leftover) else hard[idx:idx+1])
print("total",dict(tot),"unscaled failure requiring fractional LP",failure,flush=True)
```
