```python
import itertools as it
import time
from collections import Counter, defaultdict
import networkx as nx
import numpy as np
from pysat.solvers import Solver

# Exhaust fixed five-unit skeletons using a cheaper first Horn circuit.
# A bag may use its own cyclic ordering of the seven colors. On separators
# compare actual S7 orbits of triples, not phases: this is sufficient for
# gluing, and does NOT require the whole graph to map to a seven-cycle.
G=nx.icosahedral_graph()
E=sorted(tuple(sorted(e)) for e in G.edges())
ix={e:i for i,e in enumerate(E)}
def ei(a,b): return ix[tuple(sorted((a,b)))]
AUT=np.array([[ei(f[u],f[v]) for u,v in E] for f in
              nx.isomorphism.GraphMatcher(G,G).isomorphisms_iter()])
def cycles(q):
    for v in G[q[-1]]:
        if v<=q[0] or v in q: continue
        r=q+[v]
        if len(r)>=3 and v in G[r[0]] and r[1]<v: yield r
        if len(r)<7: yield from cycles(r)
C=[]; obs=defaultdict(set)
for u in range(12):
    for q in cycles([u]):
        c=tuple(ei(a,b) for a,b in zip(q,q[1:]+q[:1])); n=len(c)
        if G.subgraph(q).number_of_edges()==n: C.append(c)
        for k in range(3):
            if not 3<=n-k<=5: continue
            for J in it.combinations(range(n),k):
                U=tuple(sorted(c[a] for a in range(n) if a not in J))
                for z in it.product(((1,0,1),(3,1,1),(2,0,2),(2,1,2)),repeat=k):
                    cost=sum(v[2] for v in z); odd=n-k+sum(v[1] for v in z)
                    if cost<=2 and odd%2 and 2*cost+odd>=9:
                        obs[U].add(tuple(sorted((c[j],v[0]) for j,v in zip(J,z))))
def pats(n,t):
    out=set()
    for div in it.combinations(range(1,t),n-1):
        a=(0,)+div+(t,); ls=[y-x for x,y in zip(a,a[1:])]
        if max(ls)<=8: out.add(tuple((9-x)//2 if x%2 else x//2 for x in ls))
    return out
bad={n:set().union(*(pats(n,t) for t in (3,5,7))) for n in set(map(len,C))}
tight={n:pats(n,9)-bad[n] for n in bad}
def eligible(p):
    return min(p)>=1 and max(p)<=4 and all(tuple(p[i] for i in c) not in bad[len(c)] for c in C)
def var(i,x): return 3*i+x
def base(s,U,rs):
    n=90; add=s.add_clause
    for i in range(30):
        if i not in U:
            vs=[var(i,x) for x in (1,2,3)]; add(vs)
            for x,y in it.combinations(vs,2): add([-x,-y])
    ws={}
    def conj(vs):
        nonlocal n
        k=tuple(sorted(vs))
        if len(k)==1: return k[0]
        if k not in ws:
            n+=1; ws[k]=n
            for v in k: add([-n,v])
        return ws[k]
    why=[[] for _ in E]
    for c in C:
        for ps,t in ((bad[len(c)],False),(tight[len(c)],True)):
            for q in ps:
                if any((i in U)!=(x==4) for i,x in zip(c,q)): continue
                vs=[var(i,x) for i,x in zip(c,q) if i not in U]
                if not t: add([-v for v in vs]); continue
                mid=[i for i,x in zip(c,q) if x in (2,3)]
                if mid:
                    z=conj(vs)
                    for i in mid: why[i].append(z)
    for i in range(30):
        if i not in U: add([var(i,1)]+why[i])
    add([conj([var(i,x) for i,x in r]) for r in rs])
    return n

# Precompute good width-six orders up to icosahedral symmetry. Evaluate
# all candidate orders by the number and placement of pinned unit edges.
nb=[sum(1<<w for w in G[v]) for v in range(12)]
def plan(order):
    ns=nb[:]; bags={}; kids={v:[] for v in order}
    for v in order:
        b=[w for w in range(12) if ns[v]>>w&1]; bags[v]=tuple(b)
        for w in b: ns[w]=(ns[w]|ns[v])&~((1<<v)|(1<<w))
        if b: kids[min(b,key=order.index)].append(v)
    return bags,kids
import random
rng=random.Random(58291); plans=[]; desc=[]
for _ in range(240):
    S=set(range(12)); g=G.copy(); order=[]
    while S:
        v=min(S,key=lambda w:(len(g[w]),sum(not g.has_edge(a,b) for a,b in it.combinations(g[w],2)),rng.random()))
        g.add_edges_from(it.combinations(list(g[v]),2)); g.remove_node(v); order.append(v); S.remove(v)
    B,ch=plan(order); plans.append((order,B,ch))
    desc.append([(len(B[v])+1,[int(u in (v,)+B[v] and w in (v,)+B[v]) for u,w in E]) for v in order])
sizes=np.array([[a for a,_ in row] for row in desc])
edgein=np.array([[b for _,b in row] for row in desc],dtype=np.int8)
M=[m for m in range(128) if m.bit_count()==3]
circle=[sum(1<<((j+k)%7) for k in range(3)) for j in range(7)]
D=np.array([[3-(a&b).bit_count() for b in range(128)] for a in range(128)],dtype=np.int8)
all35=(1<<35)-1
R={x:[sum(1<<j for j,b in enumerate(M) if x-1<=3-(a&b).bit_count()<=x) for a in M] for x in range(1,5)}
def coloring(p):
    adj=[[] for _ in range(12)]
    for (u,v),x in zip(E,p): adj[u].append((v,R[x])); adj[v].append((u,R[x]))
    def dfs(dom,todo):
        if not todo: return tuple(M[x.bit_length()-1] for x in dom)
        u=min(todo,key=lambda v:dom[v].bit_count()); cand=dom[u]
        while cand:
            b=cand&-cand; cand-=b; j=b.bit_length()-1
            q=dom.copy(); q[u]=b
            for v,rs in adj[u]:
                q[v]&=rs[j]
                if not q[v]: break
            else:
                sol=dfs(q,todo-{u})
                if sol is not None: return sol
    dom=[all35]*12; dom[0]=1
    return dfs(dom,set(range(12)))
def mpair(a,b): return tuple(sorted((a,b)))
def keys(a,js):
    cols=np.zeros((len(a),7),dtype=np.uint8); b=np.arange(7,dtype=np.uint8)
    for j in js: cols=(cols<<1)|((a[:,j,None]>>b)&1)
    cols.sort(axis=1); out=np.zeros(len(a),dtype=np.int64)
    for c in cols.T: out=(out<<len(js))|c
    return out
def one_key(ms):
    cs=sorted(sum(((m>>j)&1)<<(len(ms)-1-k) for k,m in enumerate(ms)) for j in range(7))
    out=0
    for c in cs: out=out<<len(ms)|c
    return out

class Horn:
    def __init__(self,U,s,n):
        self.U=U; self.s=s; self.n=n; self.states={}; self.learned=set()
        weight=7.**sizes*(2/7)**edgein[:,:,list(U)].sum(axis=2)
        self.order,self.B,self.kids=plans[int(np.argmin(weight.sum(axis=1)))]
        self.ed={u:[(v,ix[mpair(u,v)]) for v in self.B[u] if mpair(u,v) in ix] for u in self.order}
        self.tails=[[[var(i,x) for x in (1,2,3) if not x-1<=d<=x] if i not in U
                     else ([] if d==3 else None) for d in range(4)] for i in range(30)]
    def state(self,u,k):
        if not self.B[u]: return 0
        ky=(u,int(k))
        if ky not in self.states: self.n+=1; self.states[ky]=self.n
        return self.states[ky]
    def bag(self,u):
        vs=set((u,)+self.B[u]); order=[]; a=np.empty((1,0),dtype=np.uint8)
        while vs:
            v=max(vs,key=lambda w:(sum(ix.get(mpair(w,t)) in self.U for t in order),
                                   sum(ix.get(mpair(w,t)) in self.U for t in vs if t!=w),-w))
            pins=[j for j,t in enumerate(order) if ix.get(mpair(v,t)) in self.U]
            bl=[]
            for b in (circle if order else circle[:1]):
                keep=np.ones(len(a),dtype=bool)
                for j in pins: keep&=(b&a[:,j])==0
                if np.any(keep): bl.append(np.column_stack((a[keep],np.full(keep.sum(),b,dtype=np.uint8))))
            a=np.concatenate(bl) if bl else np.empty((0,len(order)+1),dtype=np.uint8)
            order.append(v); vs.remove(v)
        jj={v:j for j,v in enumerate(order)}
        def sv(w):
            ks,inv=np.unique(keys(a,[jj[v] for v in self.B[w]]),return_inverse=True)
            return np.array([self.state(w,k) for k in ks],dtype=np.int32)[inv]
        cols=[sv(u)]+[-sv(w) for w in self.kids[u]]
        ed=[(v,i) for v,i in self.ed[u] if i not in self.U]
        cols.extend(D[a[:,jj[u]],a[:,jj[v]]] for v,i in ed)
        mat=np.unique(np.column_stack(cols),axis=0)
        h=1+len(self.kids[u]); memo={}
        for row in mat.tolist():
            ds=tuple(row[h:])
            if ds not in memo: memo[ds]=[z for d,(v,i) in zip(ds,ed) for z in self.tails[i][d]]
            self.s.add_clause([z for z in row[:h] if z]+memo[ds])
        return len(mat)
    def learn(self,p,m):
        assert all(x-1<=3-(m[u]&m[v]).bit_count()<=x for x,(u,v) in zip(p,E))
        vals=list(m)
        for u in self.order:
            z=self.state(u,one_key([vals[v] for v in self.B[u]]))
            # Add the complete local star on this witnessed boundary.
            for a in M:
                vals[u]=a; cl=[z] if z else []
                for v,i in self.ed[u]:
                    tail=self.tails[i][3-(a&vals[v]).bit_count()]
                    if tail is None: break
                    cl.extend(tail)
                else:
                    cl.extend(-self.state(w,one_key([vals[v] for v in self.B[w]])) for w in self.kids[u])
                    k=tuple(sorted(cl))
                    if k not in self.learned:
                        self.learned.add(k); self.s.add_clause(cl)
            vals[u]=m[u]

start=time.monotonic(); seen=set(); work=[]; count=Counter()
for U in it.combinations(range(30),5):
    if U in seen: continue
    orbit={tuple(row) for row in np.sort(AUT[:,U],axis=1).tolist()}
    seen.update(orbit); count["skeleton_orbits"]+=1
    g=nx.Graph(); g.add_edges_from(E[i] for i in U)
    if not nx.is_bipartite(g): continue
    count["bipartite"]+=1
    rs={r for k in (3,4,5) for c in it.combinations(U,k) for r in obs.get(c,())
        if all(i not in U for i,x in r)}
    if not rs: count["slice_all"]+=1; continue
    with Solver(name="g4") as s:
        base(s,U,rs)
        if not s.solve(): count["slice_or_not_tight"]+=1; continue
    work.append((U,sorted(rs)))
print("five-unit census",dict(count),"requiring circuits",len(work),flush=True)
# Start with skeletons with the most different obstruction locations.
work.sort(key=lambda v:(-len(v[1]),v[0]))
stat=Counter(); pending=[]; fail=None; last=-1
for j,(U,rs) in enumerate(work):
    if time.monotonic()-start>233: break
    last=j
    with Solver(name="cadical195") as s:
        H=Horn(frozenset(U),s,base(s,U,rs))
        for u in H.order: stat["cyclic_arcs"]+=H.bag(u)
        for step in range(7):
            s.conf_budget(1800); r=s.solve_limited()
            if r is False:
                stat["UNSAT_with_repairs" if step else "UNSAT_local_circle"]+=1; break
            if r is None: pending.append(j); stat["conflict_limit"]+=1; break
            pos=set(s.get_model())
            p=tuple(4 if i in U else next(x for x in (1,2,3) if var(i,x) in pos) for i in range(30))
            assert eligible(p) and any(all(p[i]==x for i,x in a) for a in rs)
            m=coloring(p)
            if m is None: fail=(j,U,''.join(map(str,p))); break
            H.learn(p,m); stat["exact_full_mask_repairs"]+=1
        else: pending.append(j); stat["repair_limit"]+=1
    if (j+1)%100==0 or fail:
        print("visited",j+1,dict(stat),"elapsed",round(time.monotonic()-start,1),flush=True)
    if fail: break
print("last sorted index",last,"remaining unvisited",len(work)-last-1,
      "visited unresolved indices",pending,"stats",dict(stat),"unscaled failure needing LP",fail,flush=True)
```
