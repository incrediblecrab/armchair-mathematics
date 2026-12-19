```python
from pathlib import Path
src = r'''
import itertools as it
import time
from collections import Counter
import networkx as nx
from pysat.solvers import Solver
from pysat.card import CardEnc,EncType

G=nx.icosahedral_graph()
E=sorted(tuple(sorted(e)) for e in G.edges())
ix={e:i for i,e in enumerate(E)}
def edge(u,v): return ix[tuple(sorted((u,v)))]
AUT=[tuple(edge(f[u],f[v]) for u,v in E)
     for f in nx.isomorphism.GraphMatcher(G,G).isomorphisms_iter()]
def cycles(s,path):
    for v in G[path[-1]]:
        if v<=s or v in path: continue
        q=path+[v]
        if len(q)>=3 and v in G[s] and q[1]<v: yield q
        if len(q)<10: yield from cycles(s,q)
def ids(q): return tuple(edge(a,b) for a,b in zip(q,q[1:]+q[:1]))
ALLC=[ids(q) for s in G for q in cycles(s,[s])]
C=[c for c in ALLC if sum(G.has_edge(u,v) for u,v in it.combinations(
    set(w for i in c for w in E[i]),2))==len(c)]
def pats(n,t):
    out=set()
    for div in it.combinations(range(1,t),n-1):
        a=(0,)+div+(t,)
        lens=[y-x for x,y in zip(a,a[1:])]
        if max(lens)<=8: out.add(tuple((9-x)//2 if x%2 else x//2 for x in lens))
    return out
BAD={n:set().union(*(pats(n,t) for t in (3,5,7) if t>=n)) for n in set(map(len,C))}
TIGHT={n:pats(n,9)-BAD[n] for n in BAD}
def valid(p):
    return min(p)>=1 and max(p)<=4 and all(tuple(p[i] for i in c) not in BAD[len(c)] for c in C)
def canon(seed):
    return min(tuple(sorted((f[i],x) for i,x in seed)) for f in AUT)

# A complementary-pair obstruction has signed cost <=2. Its zero-cost
# choices are exactly odd unit paths. All positive choices on it have
# cost 1 or 2, so the complete signed obstruction, not its skeleton,
# is a small symmetry seed. Edges outside the seed are left variable.
def seeds(nunit):
    seen=set(); reps=[]
    for c in ALLC:
        n=len(c)
        if not 5<=n<=nunit+2: continue
        for r in range(3):
            if n-r>nunit: continue
            for J in it.combinations(range(n),r):
                for a in it.product(((1,0,1),(3,1,1),(2,0,2),(2,1,2)),repeat=r):
                    cost=sum(z[2] for z in a); odd=n-r+sum(z[1] for z in a)
                    if cost>2 or not odd%2 or 2*cost+odd<9: continue
                    q=[4]*n
                    for j,z in zip(J,a): q[j]=z[0]
                    s=tuple(sorted(zip(c,q)))
                    if s in seen: continue
                    orbit={tuple(sorted((f[i],x) for i,x in s)) for f in AUT}
                    seen.update(orbit); reps.append(min(orbit))
    return sorted(reps,key=lambda s:(sum(x!=4 for i,x in s),s))

M=[x for x in range(128) if x.bit_count()==3]
ALL=(1<<35)-1
D=[[3-(a&b).bit_count() for b in M] for a in M]
R={x:[sum(1<<j for j,d in enumerate(row) if x-1<=d<=x) for row in D] for x in range(1,5)}
P={x:[a&b for a,b in zip(R[x],R[2])] if x in (1,3) else R[x] for x in R}
inc=[[(v,edge(u,v)) for v in G[u]] for u in G]
def coloring(p,prefer):
    tbl=P if prefer else R
    adj=[[(v,tbl[p[i]]) for v,i in inc[u]] for u in G]
    def dfs(dom,todo):
        if not todo: return tuple(x.bit_length()-1 for x in dom)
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

def move(p):
    mid=[i for i,x in enumerate(p) if x in (2,3)]
    sig=[0]*30
    for j,c in enumerate(C):
        if tuple(p[i] for i in c) in TIGHT[len(c)]:
            for i in c: sig[i]|=1<<j
    assert all(sig[i] for i in mid)
    for i,j in it.combinations(mid,2):
        if sig[i]!=sig[j]: continue
        for sign in (-1,1):
            q=list(p); q[i]+=1; q[j]+=sign
            if valid(q):
                q[i]-=2; q[j]-=2*sign
                if valid(q): return i,j,sign
def var(i,x): return 4*i+x

class Engine:
    def fresh(self):
        self.n+=1; return self.n
    def conj(self,vs):
        key=tuple(sorted(vs))
        if len(key)==1: return key[0]
        if key not in self.ws:
            z=self.fresh(); self.ws[key]=z
            for v in key: self.s.add_clause([-z,v])
        return self.ws[key]
    def __init__(self,seed,nunit):
        self.s=Solver(name="g4"); add=self.s.add_clause
        self.n=120; self.ws={}; self.states={}; self.arcs=set(); self.mc=set()
        forced=dict(seed); nu=nunit-sum(x==4 for x in forced.values())
        self.dom=dom=[(forced[i],) if i in forced else tuple(range(1,5 if nu else 4)) for i in range(30)]
        for i,ds in enumerate(dom):
            vs=[var(i,x) for x in ds]; add(vs)
            for x,y in it.combinations(vs,2): add([-x,-y])
        if nu:
            cc=CardEnc.equals([var(i,4) for i in range(30) if i not in forced],
                              bound=nu,top_id=self.n,encoding=EncType.seqcounter)
            self.n=cc.nv
            for cl in cc.clauses: add(cl)
        why=[[] for _ in E]
        for c in C:
            for qs,tight in ((BAD[len(c)],False),(TIGHT[len(c)],True)):
                for q in sorted(qs):
                    if any(x not in dom[i] for i,x in zip(c,q)): continue
                    vs=[var(i,x) for i,x in zip(c,q) if len(dom[i])>1]
                    if not tight: add([-v for v in vs]); continue
                    r=[i for i,x in zip(c,q) if x in (2,3)]
                    if r:
                        z=self.conj(vs)
                        for i in r: why[i].append(z)
        for i,ds in enumerate(dom):
            if any(x in (2,3) for x in ds):
                add([var(i,x) for x in (1,4) if x in ds]+why[i])
        for a in AUT:
            if all(a[i]==i for i in range(30)) or {a[i]:x for i,x in seed}!=forced: continue
            pref=[]
            for i,j in enumerate(a):
                if i==j or len(dom[i])==1: continue
                for x in dom[i]:
                    for y in dom[j]:
                        if x>y: add(pref+[-var(i,x),-var(j,y)])
                z=self.fresh()
                for x in dom[i]: add(pref+[-var(i,x),-var(j,x),z])
                pref=[-z]
        self.bad=[[tuple(var(i,x) for x in ds if not x-1<=d<=x)
                   if any(x-1<=d<=x for x in ds) else None for d in range(4)]
                  for i,ds in enumerate(dom)]
        # Eliminate through a small separator, keeping as many seed units
        # on the boundary as possible. Store each subproblem modulo S_7.
        live=set(range(12)); g=G.copy(); order=[]; self.B={}; self.kids={u:[] for u in G}
        while live:
            def priority(u):
                ns=set(g[u])
                fill=sum(not g.has_edge(a,b) for a,b in it.combinations(ns,2))
                pinned=sum(a in ns and b in ns for i,x in seed if x==4 for a,b in [E[i]])
                return len(ns),fill,-pinned,u
            u=min(live,key=priority); ns=tuple(sorted(g[u]))
            self.B[u]=ns
            g.add_edges_from(it.combinations(ns,2)); g.remove_node(u)
            order.append(u); live.remove(u)
        self.order=order
        for u in order:
            if self.B[u]:
                parent=min(self.B[u],key=order.index); self.kids[parent].append(u)
        self.scope={u:[(v,i) for v,i in inc[u] if v in self.B[u]] for u in order}
        self.root=order[-1]
    def profile(self):
        pos=set(self.s.get_model())
        return tuple(next(x for x in ds if var(i,x) in pos) for i,ds in enumerate(self.dom))
    def cutmove(self,i,j,d):
        assert (i,j,d) not in self.mc; self.mc.add((i,j,d))
        reasons=set()
        for c in C:
            if i not in c and j not in c: continue
            for b in BAD[len(c)]:
                for sgn in (-1,1):
                    q=tuple(x-sgn*((k==i)+d*(k==j)) for k,x in zip(c,b))
                    if all(x in self.dom[k] and (k not in (i,j) or x in (2,3)) for k,x in zip(c,q)):
                        reasons.add(self.conj([var(k,x) for k,x in zip(c,q) if len(self.dom[k])>1]))
        self.s.add_clause([var(k,x) for k in (i,j) for x in self.dom[k] if x in (1,4)]+sorted(reasons))
    def state(self,u,m):
        ns=self.B[u]
        if not ns: return 0
        # Canonical seven columns; sorting permits independent palette
        # permutations when gluing two partial colorings along this bag.
        cols=tuple(sorted(sum(((M[m[v]]>>j)&1)<<i for i,v in enumerate(ns)) for j in range(7)))
        key=u,cols
        z=self.states.get(key)
        if z is None: z=self.fresh(); self.states[key]=z
        return z
    def learn(self,p,m):
        assert all(x-1<=D[m[u]][m[v]]<=x for x,(u,v) in zip(p,E))
        vals=list(m)
        for u in self.order:
            z=self.state(u,vals)
            kids=self.kids[u]
            # For leaves, compile ALL center masks, proving exact local
            # extension for every edge labeling, not just this profile.
            for a in (range(35) if not kids else (m[u],)):
                vals[u]=a
                key=[z] if z else []
                for v,i in self.scope[u]:
                    r=self.bad[i][D[a][vals[v]]]
                    if r is None: break
                    key.extend(r)
                else:
                    key.extend(-self.state(v,vals) for v in kids)
                    k=tuple(sorted(key))
                    if k not in self.arcs:
                        self.arcs.add(k); self.s.add_clause(k)
            vals[u]=m[u]
'''
Path("ico_seed_dp.py").write_text(src)
exec(compile(src,"ico_seed_dp.py","exec"))
t0=time.monotonic()
se=seeds(4)
print("four-unit signed obstruction orbits",len(se),
      "by (length,pinned units)",dict(Counter((len(s),sum(x==4 for i,x in s)) for s in se)),flush=True)
stats=Counter(); done=[]; incomplete=[]; fail=None
for j,seed in enumerate(se):
    if time.monotonic()-t0>235: break
    H=Engine(seed,4); start=time.monotonic(); local=Counter()
    while time.monotonic()-start<min(40,223/len(se)) and time.monotonic()-t0<240:
        if not H.s.solve(): done.append(j); break
        p=H.profile(); assert valid(p) and p.count(4)==4
        mv=move(p)
        if mv:
            H.cutmove(*mv); local["global_move_cuts"]+=1
        else:
            m=coloring(p,True)
            if m is None: m=coloring(p,False)
            if m is None: fail=(j,seed,''.join(map(str,p))); break
            H.learn(p,m); local["exact_mask_models"]+=1
    else: incomplete.append(j)
    local["bag_states"]=len(H.states); local["Horn_arcs"]=len(H.arcs)
    H.s.delete(); stats.update(local)
    print(j,seed,"exhausted",j in done,dict(local),"elapsed",round(time.monotonic()-t0,1),flush=True)
    if fail: break
print("complete",done,"incomplete",incomplete,"total",dict(stats),"needs_fractional_LP",fail)
```
