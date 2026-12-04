```python
import itertools as it
import time
from collections import Counter, defaultdict
import networkx as nx
from pysat.solvers import Solver

G = nx.icosahedral_graph()
E = sorted(tuple(sorted(e)) for e in G.edges())
ix = {e:i for i,e in enumerate(E)}
def ei(u,v): return ix[tuple(sorted((u,v)))]
AUT = [tuple(ei(f[u],f[v]) for u,v in E)
       for f in nx.isomorphism.GraphMatcher(G,G).isomorphisms_iter()]
def canon(U): return min(tuple(sorted(f[i] for i in U)) for f in AUT)
def cycles(s,path):
    for v in G[path[-1]]:
        if v<=s or v in path: continue
        q=path+[v]
        if len(q)>=3 and v in G[s] and q[1]<v: yield q
        if len(q)<9: yield from cycles(s,q)
def ids(q): return tuple(ei(a,b) for a,b in zip(q,q[1:]+q[:1]))
C=[]; short=[]
for s in range(12):
    for q in cycles(s,[s]):
        c=ids(q)
        if len(c)<=6: short.append(c)
        if all(not G.has_edge(q[a],q[b]) for a in range(len(q))
               for b in range(a+2,len(q)) if (a,b)!=(0,len(q)-1)):
            C.append(c)
def pats(n,t):
    out=set()
    for sep in it.combinations(range(1,t),n-1):
        a=(0,)+sep+(t,)
        ls=[y-x for x,y in zip(a,a[1:])]
        if max(ls)<=8: out.add(tuple((9-x)//2 if x%2 else x//2 for x in ls))
    return out
BAD={n:set().union(*(pats(n,t) for t in (3,5,7) if t>=n)) for n in set(map(len,C))}
TIGHT={n:pats(n,9)-BAD[n] for n in BAD}
def valid(p):
    return min(p)>=1 and max(p)<=4 and all(tuple(p[i] for i in c) not in BAD[len(c)] for c in C)

# Enumerate the ACTUAL obstructions to the complementary-pair slice,
# not the more conservative quotient-interval conflicts from turn 4.
# A signed cycle of cost <3 has at most two nonunit edges, length <=6
# for four units, and original odd length 2*cost + number_of_odd_choices.
obs=defaultdict(set)
for c in short:
    n=len(c)
    for r in range(3):
        if not 0<=n-r<=4: continue
        for js in it.combinations(range(n),r):
            U=tuple(sorted(c[a] for a in range(n) if a not in js))
            for z in it.product(((1,0,1),(3,1,1),(2,0,2),(2,1,2)),repeat=r):
                cost=sum(v[2] for v in z); odd=n-r+sum(v[1] for v in z)
                if cost<=2 and odd%2 and 2*cost+odd>=9:
                    obs[U].add(tuple(sorted((c[j],v[0]) for j,v in zip(js,z))))
def reasons(U):
    return {r for n in (3,4) for uu in it.combinations(U,n)
            for r in obs.get(uu,()) if all(i not in U for i,x in r)}

def var(i,x): return 3*i+x
def move(p):
    mid=[i for i,x in enumerate(p) if x in (2,3)]
    sig=[0]*30
    for j,c in enumerate(C):
        if tuple(p[i] for i in c) in TIGHT[len(c)]:
            for i in c: sig[i]|=1<<j
    assert all(sig[i] for i in mid)
    for i,j in it.combinations(mid,2):
        if sig[i]!=sig[j]: continue
        for d in (-1,1):
            q=list(p); q[i]+=1; q[j]+=d
            if valid(q):
                q[i]-=2; q[j]-=2*d
                if valid(q): return i,j,d

M=[m for m in range(128) if m.bit_count()==3]
ALL=(1<<35)-1
D=[[3-(a&b).bit_count() for b in M] for a in M]
R={x:[sum(1<<j for j,d in enumerate(row) if x-1<=d<=x) for row in D] for x in range(1,5)}
inc=[[(v,ei(u,v)) for v in sorted(G[u])] for u in range(12)]
assert all(set(E[i])=={u,v} for u in range(12) for v,i in inc[u])
def coloring(p):
    adj=[[(v,R[p[i]]) for v,i in inc[u]] for u in range(12)]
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

# One coloring now learns every maximal independent collection of free
# centers. Share star-extension gates between templates, up to S_7.
stars=sorted(tuple(sorted(s)) for s in nx.find_cliques(nx.complement(G)))
out={s:[i for i,(u,v) in enumerate(E) if u not in s and v not in s] for s in stars}
class Engine:
    def fresh(self): self.n+=1; return self.n
    def conj(self,vs):
        key=tuple(sorted(vs))
        if len(key)==1: return key[0]
        if key not in self.ws:
            z=self.fresh(); self.ws[key]=z
            for v in key: self.s.add_clause([-z,v])
        return self.ws[key]
    def __init__(self,U,obs):
        self.U=U=frozenset(U); self.ws={}; self.n=90
        self.s=Solver(name="g4"); add=self.s.add_clause
        self.gc={}; self.raw={}; self.mc=set()
        self.bad=[[tuple(var(i,x) for x in (1,2,3) if not x-1<=d<=x)
                   if i not in U else (() if d==3 else None) for d in range(4)] for i in range(30)]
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
        add([self.conj([var(i,x) for i,x in r]) for r in sorted(obs)])
        for a in AUT:
            if {a[i] for i in U}!=U: continue
            pref=[]
            for i,j in enumerate(a):
                if i==j or i in U: continue
                for x,y in ((2,1),(3,1),(3,2)): add(pref+[-var(i,x),-var(j,y)])
                z=self.fresh()
                for x in (1,2,3): add(pref+[-var(i,x),-var(j,x),z])
                pref=[-z]
    def profile(self):
        pos=set(self.s.get_model())
        return tuple(4 if i in self.U else next(x for x in (1,2,3) if var(i,x) in pos) for i in range(30))
    def cutmove(self,i,j,d):
        assert (i,j,d) not in self.mc; self.mc.add((i,j,d))
        reasons=set()
        for c in C:
            if i not in c and j not in c: continue
            for b in BAD[len(c)]:
                for s in (-1,1):
                    q=tuple(x-s*((k==i)+d*(k==j)) for k,x in zip(c,b))
                    if all((x==4 if k in self.U else 1<=x<=3) and
                           (k not in (i,j) or x in (2,3)) for k,x in zip(c,q)):
                        reasons.add(self.conj([var(k,x) for k,x in zip(c,q) if k not in self.U]))
        self.s.add_clause([var(i,1),var(j,1)]+sorted(reasons))
    def gate(self,u,m):
        ns=tuple(m[v] for v,i in inc[u])
        k=(u,ns)
        if k in self.raw: return self.raw[k]
        ck=(u,tuple(sorted(sum(((M[a]>>b)&1)<<j for j,a in enumerate(ns)) for b in range(7))))
        if ck not in self.gc:
            f=self.fresh(); self.gc[ck]=f; fam=set()
            for a in range(35):
                cl=[]
                for b,(_,i) in zip(ns,inc[u]):
                    z=self.bad[i][D[a][b]]
                    if z is None: break
                    cl.extend(z)
                else: fam.add(tuple(cl))
            for cl in sorted(fam): self.s.add_clause([-f,*cl])
        f=self.gc[ck]; self.raw[k]=f; return f
    def learn(self,p,m):
        ds=[D[m[u]][m[v]] for u,v in E]
        assert all(x-1<=d<=x for x,d in zip(p,ds))
        gs=[self.gate(u,m) for u in range(12)]
        bad=[self.bad[i][d] for i,d in enumerate(ds)]
        for s in stars:
            self.s.add_clause([gs[u] for u in s]+[v for i in out[s] for v in bad[i]])

t0=time.monotonic()
us=[()]
for _ in range(4):
    us=sorted({canon(u+(i,)) for u in us for i in range(30) if i not in u})
pool=[]
for U in us:
    g=nx.Graph(); g.add_edges_from(E[i] for i in U)
    if nx.is_bipartite(g): pool.append(U)
timeouts={(0,1,5,14),(0,1,5,27),(0,1,7,11),(0,1,7,13),(0,1,7,20),(0,1,8,10),(0,1,10,11)}
pending=[U for U in pool if U>(0,1,10,26) or U in timeouts]
work=[]; slice_only=0
for U in pending:
    obsU=reasons(U)
    if obsU:
        H=Engine(U,obsU)
        if H.s.solve(): work.append((U,obsU))
        else: slice_only+=1
        H.s.delete()
    else: slice_only+=1
print("4-unit bipartite orbits",len(pool),"past cutoff or timeout",len(pending),
      "discharged by slice/tight test",slice_only,"need templates",len(work),
      "free-center sets",Counter(map(len,stars)),flush=True)
total=Counter(); finished=[]; unresolved=[]; fail=None
for j,(U,obsU) in enumerate(work):
    if time.monotonic()-t0>242:
        unresolved.extend(v for v,r in work[j:]); break
    H=Engine(U,obsU); start=time.monotonic()
    while time.monotonic()-t0<245 and time.monotonic()-start<20:
        if not H.s.solve(): finished.append(U); break
        p=H.profile()
        assert valid(p) and any(all(p[i]==x for i,x in r) for r in obsU)
        mv=move(p)
        if mv:
            H.cutmove(*mv); total["global_pair_cuts"]+=1
        else:
            m=coloring(p)
            if m is None:
                fail=(U,''.join(map(str,p))); break
            H.learn(p,m); total["exact_mask_templates"]+=1
    else: unresolved.append(U)
    total["distinct_star_gates"]+=len(H.gc)
    H.s.delete()
    if (j+1)%10==0 or fail:
        print("visited",j+1,"exhausted",len(finished),dict(total),
              "elapsed",round(time.monotonic()-t0,1),flush=True)
    if fail: break
print("finished",len(finished),"unresolved",unresolved,"unscaled failure needing LP",fail,
      "totals",dict(total),"elapsed",round(time.monotonic()-t0,1),flush=True)
```
