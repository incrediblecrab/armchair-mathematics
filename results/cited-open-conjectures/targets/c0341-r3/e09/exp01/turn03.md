```python
from pathlib import Path
from collections import Counter
import itertools as it
import time
import networkx as nx
from pysat.solvers import Solver

# A face of the terminal-mask LP has a useful exact separation test.
# Reserve one empty color and distribute the remaining mass in complementary
# pairs. A cut measure of total 3 then gives marginal 3 and distance d_e.
# We need p_e-1 <= d_e <= min(p_e,3). On the planar core, the cut polytope
# is described by the signed cycle inequalities. Complete the intervals one
# edge at a time: if shortest even/odd signed costs between its endpoints
# are a,b, set its complementary costs to d,3-d with 3-b <= d <= a.
# This interval is nonempty if every odd signed closed walk costs >=3;
# a new shortest obstruction either uses this edge once, or uses its two
# choices at total cost 3. Start with costs p and 4-p (cap at 3).
#
# For exactly three unit edges, failure requires a pentagon with all five
# odd choices, labeled 4,4,4,3,3 in some order: <=3 odd choices cannot
# fail by the original odd-girth bound (uncapped costs = (L-#odd)/2),
# and cost <=2 permits at most two non-unit edges. Include CHORDED pentagons.

code = r'''
from collections import Counter
import itertools as it
import time
import networkx as nx
from pysat.solvers import Solver
G=nx.icosahedral_graph()
E=sorted(tuple(sorted(e)) for e in G.edges())
ix={e:i for i,e in enumerate(E)}
def edge(u,v): return ix[tuple(sorted((u,v)))]
AUT=sorted({tuple(edge(a[u],a[v]) for u,v in E)
            for a in nx.algorithms.isomorphism.GraphMatcher(G,G).isomorphisms_iter()})
def cycles(s,path):
    for v in G[path[-1]]:
        if v<=s or v in path: continue
        q=path+[v]
        if len(q)>=3 and v in G[s] and q[1]<v:
            yield q
        if len(q)<9: yield from cycles(s,q)
def ids(q): return tuple(edge(a,b) for a,b in zip(q,q[1:]+q[:1]))
C=[]; P5=[]
for s in G:
    for q in cycles(s,[s]):
        if len(q)==5: P5.append(frozenset(ids(q)))
        if G.subgraph(q).number_of_edges()==len(q): C.append(ids(q))
C.sort()
def patterns(n,t):
    out=set()
    for div in it.combinations(range(1,t),n-1):
        a=(0,)+div+(t,)
        L=[b-c for b,c in zip(a[1:],a)]
        if max(L)<=8: out.add(tuple((9-x)//2 if x%2 else x//2 for x in L))
    return out
BAD={n:set().union(*(patterns(n,t) for t in (3,5,7) if t>=n)) for n in {len(c) for c in C}}
TIGHT={n:patterns(n,9)-BAD[n] for n in BAD}
def eligible(p):
    return min(p)>=1 and max(p)<=4 and all(tuple(p[i] for i in c) not in BAD[len(c)] for c in C)
def canon(U): return min(tuple(sorted(a[i] for i in U)) for a in AUT)
def var(i,x): return 3*i+x
def bip(U):
    g=nx.Graph(); g.add_edges_from(E[i] for i in U)
    return nx.is_bipartite(g)

class Engine:
    def __init__(self,U,pents):
        self.U=U=frozenset(U)
        self.s=Solver(name="g4"); add=self.s.add_clause
        self.n=90; self.wit={}; self.pairs=set()
        for i in range(30):
            if i not in U:
                vs=[var(i,x) for x in (1,2,3)]; add(vs)
                for x,y in it.combinations(vs,2): add([-x,-y])
        why=[[] for _ in E]
        for c in C:
            for q in BAD[len(c)]:
                if all((d==4)==(i in U) for i,d in zip(c,q)):
                    add([-var(i,d) for i,d in zip(c,q) if i not in U])
            for q in sorted(TIGHT[len(c)]):
                if not all((d==4)==(i in U) for i,d in zip(c,q)): continue
                r=[i for i,d in zip(c,q) if d in (2,3)]
                if not r: continue
                z=self.conj([var(i,d) for i,d in zip(c,q) if i not in U])
                for i in r: why[i].append(z)
        for i in range(30):
            if i not in U: add([var(i,1)]+why[i])
        if pents is not None:
            add([self.conj([var(i,3) for i in c-U]) for c in pents])
        for a in AUT:
            if {a[i] for i in U}!=U: continue
            pref=[]
            for i,j in enumerate(a):
                if i==j or i in U: continue
                for x,y in ((2,1),(3,1),(3,2)): add(pref+[-var(i,x),-var(j,y)])
                self.n+=1; z=self.n
                for x in (1,2,3): add(pref+[-var(i,x),-var(j,x),z])
                pref=[-z]
    def conj(self,vs):
        key=tuple(sorted(vs))
        if len(key)==1: return key[0]
        if key not in self.wit:
            self.n+=1; self.wit[key]=self.n
            for v in key: self.s.add_clause([-self.n,v])
        return self.wit[key]
    def profile(self):
        pos={x for x in self.s.get_model() if x>0}
        return tuple(4 if i in self.U else next(x for x in (1,2,3) if var(i,x) in pos) for i in range(30))
    def exclude_move(self,i,j,d):
        # Exclude EVERY midpoint admitting this move, not just this model.
        assert (i,j,d) not in self.pairs
        self.pairs.add((i,j,d))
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
            if not eligible(q): continue
            q[i]-=2; q[j]-=2*sign
            if eligible(q): return i,j,sign

M=[m for m in range(128) if m.bit_count()==3]
ALL=(1<<35)-1
R={x:[sum(1<<j for j,b in enumerate(M) if x-1<=3-(a&b).bit_count()<=x)
      for a in M] for x in range(1,5)}
def coloring(p):
    adj=[[] for _ in range(12)]
    for (u,v),x in zip(E,p):
        adj[u].append((v,R[x])); adj[v].append((u,R[x]))
    def search(dom,todo):
        if not todo: return tuple(M[x.bit_length()-1] for x in dom)
        u=min(todo,key=lambda v:dom[v].bit_count())
        rest=todo-{u}; cand=dom[u]
        while cand:
            b=cand&-cand; cand-=b; j=b.bit_length()-1
            d=dom.copy(); d[u]=b
            for v,rows in adj[u]:
                d[v]&=rows[j]
                if not d[v]: break
            else:
                sol=search(d,rest)
                if sol is not None: return sol
    dom=[ALL]*12; dom[0]=1
    return search(dom,set(range(12)))
IND=[frozenset(vs) for vs in it.combinations(range(12),3) if G.subgraph(vs).number_of_edges()==0]
inc=[[i for i,e in enumerate(E) if u in e] for u in range(12)]
def flexible_block(H,p,m):
    ds=[3-(m[u]&m[v]).bit_count() for u,v in E]
    assert all(x-1<=d<=x for x,d in zip(p,ds))
    assert all(z in M for z in m)
    # Choose independent stars to maximize the number of alternative labels
    # their centers can accommodate without moving any other terminal mask.
    F=[]; score=[]
    for u in range(12):
        clauses=set()
        for z in M:
            bad=[]; ok=True
            for i in inc[u]:
                a,b=E[i]; v=a^b^u
                d=3-(z&m[v]).bit_count()
                if i in H.U:
                    if d!=3: ok=False; break
                else:
                    bad.extend(var(i,x) for x in (1,2,3) if not x-1<=d<=x)
            if ok: clauses.add(tuple(sorted(bad)))
        F.append(clauses)
        score.append(sum(len(c) for c in clauses)/(1+len(clauses)) + 2*len(clauses))
    S=max(IND,key=lambda T:sum(score[u] for u in T))
    disj=[var(i,x) for i,(u,v) in enumerate(E) if u not in S and v not in S and i not in H.U
          for x in (1,2,3) if not x-1<=ds[i]<=x]
    for u in S:
        H.n+=1; f=H.n
        for c in F[u]: H.s.add_clause([-f]+list(c))
        disj.append(f)
    H.s.add_clause(disj)
'''
path=Path.cwd()/"ico_three_surface.py"
path.write_text(code)
exec(compile(code,str(path),"exec"))

us=sorted({canon(u) for u in it.combinations(range(30),3) if bip(u)})
work=[(u,[c for c in P5 if set(u)<=c]) for u in us]
print("3-unit bipartite classes",len(us),"all simple pentagons",len(P5),
      "potentially obstructing pentagons per class",dict(sorted(Counter(len(cs) for u,cs in work).items())),flush=True)
hard=[(u,cs) for u,cs in work if cs]
t0=time.monotonic(); failures=[]
for U,cs in hard:
    t=time.monotonic(); H=Engine(U,cs); stats=Counter()
    limit=min(16,202/len(hard))
    while time.monotonic()-t<limit:
        if not H.s.solve():
            stats["EXHAUSTED"]=1; break
        p=H.profile(); assert eligible(p)
        mv=move(p)
        if mv:
            H.exclude_move(*mv); stats["global_move_cuts"]+=1
        else:
            m=coloring(p)
            if m is None:
                failures.append((U,''.join(map(str,p))))
                break
            flexible_block(H,p,m); stats["exact_star_templates"]+=1
    H.s.delete()
    print(U,dict(stats),"seconds",round(time.monotonic()-t,2),flush=True)
    if failures: break
print("unscaled failures (not fractional certificates)",failures,"elapsed",round(time.monotonic()-t0,1))
```
