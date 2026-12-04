```python
import itertools as it
import time
from collections import Counter
import networkx as nx
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

# Exact fractional subfamily: use three singleton colors (one per terminal)
# and four more units of palette in complementary pairs. The latter give
# marginal 2. Distances within a signed component are 0 or 2; distances
# between components are 1 (use independent fair bits). The total marginal
# is 3 in mass 7. A single template fixes only the three-color assignment,
# NOT the components, the signs, or the remaining unit-edge locations.
G=nx.icosahedral_graph()
E=sorted(tuple(sorted(e)) for e in G.edges())
ix={e:i for i,e in enumerate(E)}
def ei(a,b): return ix[tuple(sorted((a,b)))]
AUT=[tuple(ei(f[u],f[v]) for u,v in E)
     for f in nx.isomorphism.GraphMatcher(G,G).isomorphisms_iter()]
def induced(s,path):
    for v in G[path[-1]]:
        if v<=s or v in path or any(v in G[w] for w in path[1:-1]): continue
        q=path+[v]
        if len(q)>=3 and v in G[s]:
            if q[1]<v: yield tuple(ei(a,b) for a,b in zip(q,q[1:]+q[:1]))
        else: yield from induced(s,q)
C=sorted(c for s in range(12) for c in induced(s,[s]))
def patterns(n,t):
    out=set()
    for div in it.combinations(range(1,t),n-1):
        a=(0,)+div+(t,)
        ls=[y-x for x,y in zip(a,a[1:])]
        if max(ls)<=8: out.add(tuple((9-x)//2 if x%2 else x//2 for x in ls))
    return out
BAD={n:set().union(*(patterns(n,t) for t in (3,5,7) if t>=n)) for n in set(map(len,C))}
TIGHT={n:patterns(n,9)-BAD[n] for n in BAD}
def valid(p):
    return min(p)>=1 and max(p)<=4 and all(tuple(p[i] for i in c) not in BAD[len(c)] for c in C)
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

# Precompute all 3-partitions, independent of vertex iteration order.
import numpy as np
aa=np.arange(3**11,dtype=np.int32)
F=np.zeros((len(aa),12),dtype=np.int8)
for i in range(1,12):
    F[:,i]=aa%3; aa//=3
F=F[np.all((F!=2)|(np.maximum.accumulate(F==1,axis=1)),axis=1)]
DE=(F[:,[u for u,v in E]]!=F[:,[v for u,v in E]]).astype(np.int8)
assert len(F)==88574
def components(q):
    adj=[[] for _ in range(12)]
    for (u,v),x in zip(E,q):
        if x not in (0,3): continue
        b=int(x==3); adj[u].append((v,b)); adj[v].append((u,b))
    c=[-1]*12; t=[0]*12
    for u in range(12):
        if c[u]>=0: continue
        c[u]=u; todo=[u]
        while todo:
            v=todo.pop()
            for w,b in adj[v]:
                if c[w]<0: c[w]=u; t[w]=t[v]^b; todo.append(w)
                elif t[w]!=(t[v]^b): return None
    d=tuple(2*(t[u]^t[v]) if c[u]==c[v] else 1 for u,v in E)
    if all(x-1<=y<=x for x,y in zip(q,d)): return c,t,d
def template(p):
    units=[i for i,x in enumerate(p) if x==4]
    cand=np.flatnonzero(DE[:,units].all(axis=1))
    # Prefer few new forced equalities/oppositions.
    extra=np.zeros(len(cand),dtype=np.int8)
    for i,x in enumerate(p):
        if x==1: extra+=DE[cand,i]
        if x==3: extra+=1-DE[cand,i]
    for j in cand[np.argsort(extra,kind='stable')]:
        q=tuple(x-int(y) for x,y in zip(p,DE[j]))
        w=components(q)
        if w is not None:
            c,t,d=w
            assert all(x-1<=dd+int(z)<=x for x,dd,z in zip(p,d,DE[j]))
            return int(j),c,t
    return None

def exact_masses(p,j,c,t):
    roots=sorted(set(c)); mass=Counter(); den=2**len(roots)
    for h in range(3):
        mass[sum(1<<u for u in range(12) if F[j,u]==h)]+=den
    for b in range(den):
        m=sum(1<<u for u in range(12) if ((b>>roots.index(c[u]))&1)^t[u])
        mass[m]+=4
    assert sum(mass.values())==7*den
    assert all(sum(x for b,x in mass.items() if b>>u&1)==3*den for u in range(12))
    for (u,v),x in zip(E,p):
        r=sum(w for b,w in mass.items() if b>>u&b>>v&1)
        assert (x-1)*den<=3*den-r<=x*den
    return den,len(mass)

def var(i,x): return 4*i+x
class Engine:
    def fresh(self): self.n+=1; return self.n
    def __init__(self,seed):
        self.s=Solver(name="cadical195"); self.n=120; self.seen=set(); self.mc=set()
        forced=dict(seed); add=self.s.add_clause
        self.dom=dom=[(forced[i],) if i in forced else (1,2,3,4) for i in range(30)]
        for i,ds in enumerate(dom):
            vs=[var(i,x) for x in ds]; add(vs)
            for a,b in it.combinations(vs,2): add([-a,-b])
        un=[var(i,4) for i in range(30) if i not in forced]
        k=sum(x==4 for x in forced.values())
        for fn,b in ((CardEnc.atleast,5-k),(CardEnc.atmost,8-k)):
            if fn==CardEnc.atleast and b<=0: continue
            enc=fn(lits=un,bound=b,top_id=self.n,encoding=EncType.seqcounter)
            self.n=max(self.n,enc.nv)
            for cl in enc.clauses: add(cl)
        why=[[] for _ in E]
        for c in C:
            for qs,tight in ((BAD[len(c)],False),(TIGHT[len(c)],True)):
                for q in sorted(qs):
                    if any(x not in dom[i] for i,x in zip(c,q)): continue
                    vs=[var(i,x) for i,x in zip(c,q) if len(dom[i])>1]
                    if not tight: add([-v for v in vs]); continue
                    r=[i for i,x in zip(c,q) if x in (2,3)]
                    if r:
                        z=self.fresh()
                        for v in vs: add([-z,v])
                        for i in r: why[i].append(z)
        for i,ds in enumerate(dom):
            if any(x in (2,3) for x in ds): add([var(i,x) for x in ds if x in (1,4)]+why[i])
        for a in AUT:
            if {a[i]:x for i,x in seed}!=forced: continue
            pref=[]
            for i,j in enumerate(a):
                if i==j or len(dom[i])==1: continue
                for x,y in it.combinations(dom[i],2): add(pref+[-var(i,y),-var(j,x)])
                z=self.fresh()
                for x in dom[i]: add(pref+[-var(i,x),-var(j,x),z])
                pref=[-z]
    def profile(self):
        pos=set(self.s.get_model())
        return tuple(next(x for x in ds if var(i,x) in pos) for i,ds in enumerate(self.dom))
    def parity(self,vs,b):
        vs=list(vs); add=self.s.add_clause
        if not vs:
            if b: add([])
            return
        a=vs.pop()
        for v in vs:
            z=self.fresh()
            for x,y in it.product((0,1),repeat=2):
                add([(-a if x else a),(-v if y else v),(z if x^y else -z)])
            a=z
        add([a if b else -a])
    def block(self,j):
        # A failed template either has an impossible label, or has an
        # Eulerian signed edge set of odd sign with total signed cost <=1.
        # For q=p-delta in 0..3, costs are q (even) and 3-q (odd).
        # This is exact: contract the cost-zero signed components; if
        # consistent, distance 1 works between all different components.
        assert j not in self.seen; self.seen.add(j)
        inc=[[] for _ in range(12)]; odd=[]; weak=[]; invalid=[]
        for i,((u,v),ds) in enumerate(zip(E,self.dom)):
            f=int(DE[j,i])
            if not f and 4 in ds: invalid.append(var(i,4))
            flags=[]
            for t in (0,1):
                def cost(x): return 3-(x-f) if t else x-f
                allowed=[x for x in ds if 0<=x-f<=3 and cost(x)<=1]
                if not allowed: continue
                a=self.fresh(); flags.append(a)
                self.s.add_clause([-a]+[var(i,x) for x in allowed])
                inc[u].append(a); inc[v].append(a)
                if t: odd.append(a)
                w=[x for x in allowed if cost(x)==1]
                if w:
                    if w==allowed: weak.append(a)
                    else:
                        z=self.fresh(); weak.append(z)
                        for x in w: self.s.add_clause([-a,-var(i,x),z])
            if len(flags)==2: self.s.add_clause([-z for z in flags])
        # Optional dummy odd bit when there is an invalid edge.
        if invalid:
            z=self.fresh(); self.s.add_clause([-z]+invalid); odd.append(z)
        for vs in inc: self.parity(vs,0)
        self.parity(odd,1)
        if len(weak)>1:
            enc=CardEnc.atmost(weak,bound=1,top_id=self.n,encoding=EncType.seqcounter)
            self.n=enc.nv
            for cl in enc.clauses: self.s.add_clause(cl)
    def cutmove(self,i,j,d):
        assert (i,j,d) not in self.mc; self.mc.add((i,j,d))
        reasons=[]
        for c in C:
            if i not in c and j not in c: continue
            for b in BAD[len(c)]:
                for sgn in (-1,1):
                    q=tuple(x-sgn*((k==i)+d*(k==j)) for k,x in zip(c,b))
                    if all(x in self.dom[k] and (k not in (i,j) or x in (2,3)) for k,x in zip(c,q)):
                        z=self.fresh(); reasons.append(z)
                        for k,x in zip(c,q):
                            if len(self.dom[k])>1: self.s.add_clause([-z,var(k,x)])
        self.s.add_clause([var(k,x) for k in (i,j) for x in self.dom[k] if x in (1,4)]+reasons)

# All pentagon-obstruction seed orbits 44433, without fixing any other edge.
rep=set()
def pents(q):
    if len(q)==5:
        if q[0] in G[q[-1]] and q[1]<q[-1]: yield q
        return
    for v in G[q[-1]]:
        if v>q[0] and v not in q: yield from pents(q+[v])
for u in range(12):
    for q in pents([u]):
        c=[ei(a,b) for a,b in zip(q,q[1:]+q[:1])]
        for U in it.combinations(c,3):
            seed=[(i,4 if i in U else 3) for i in c]
            rep.add(min(tuple(sorted((f[i],x) for i,x in seed)) for f in AUT))
print("three-color partitions",len(F),"pentagon seed orbits",len(rep),flush=True)
start=time.monotonic(); failures=[]; completed=[]; total=Counter(); example=None
for si,seed in enumerate(sorted(rep)):
    h=Engine(seed); t0=time.monotonic(); st=Counter()
    while time.monotonic()-t0<24 and time.monotonic()-start<225:
        h.s.conf_budget(3000); sat=h.s.solve_limited()
        if sat is None: st["SAT_budget"]+=1; continue
        if not sat: completed.append(si); break
        p=h.profile(); assert valid(p) and 5<=p.count(4)<=8
        mv=move(p)
        if mv: h.cutmove(*mv); st["global_move_cuts"]+=1; continue
        cert=template(p)
        if cert is None:
            failures.append((si,''.join(map(str,p))))
            # A restricted-slice failure is NOT an infeasible terminal LP.
            break
        j,c,t=cert; den,supp=exact_masses(p,j,c,t); h.block(j); st["exact_fractional_templates"]+=1
        if example is None:
            example=(''.join(map(str,p)),F[j].tolist(),c,t,den,supp)
            lits=[var(i,x) for i,x in enumerate(p)]
            assert not h.s.solve(assumptions=lits)
    h.s.delete(); total.update(st)
    print("seed",si,seed,dict(st),"exhausted",si in completed,"slice failure",failures[-1:] if failures and failures[-1][0]==si else [],
          "elapsed",round(time.monotonic()-start,1),flush=True)
    if time.monotonic()-start>=225: break
print("total",dict(total),"complete",completed,"restricted-slice failures needing full LP",failures,
      "exact example (profile, singleton colors, roots, signs, denominator, support)",example,flush=True)
```
