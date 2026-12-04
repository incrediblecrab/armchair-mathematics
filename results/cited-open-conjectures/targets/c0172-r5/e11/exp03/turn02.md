```python
from pathlib import Path
src = r'''
from collections import Counter, defaultdict
from itertools import combinations
from pysat.solvers import Solver

def f(*v): return tuple(sorted(v))
G=tuple(sorted(f(*t) for t in [
 (0,1,2),(0,1,7),(0,7,6),(0,6,5),(0,5,4),(0,4,3),(0,3,2),
 (3,4,11),(3,11,2),(5,4,12),(5,12,6),(1,9,7),(7,9,13),(13,9,8),
 (8,9,1),(4,11,12),(11,12,10),(2,11,10),(6,12,10),(6,10,13),
 (6,13,7),(13,10,8),(2,10,8),(2,8,1)]))
K={3,5,9}
p1=list(range(14))
p2=[1,0,2]+list(range(14,25))
p3=[0,p2[7],1]+list(range(25,36))
BK={p[v] for p in (p1,p2,p3) for v in K}
z1,z4=p1[7],p3[3]
AB={f(0,1,z1),f(0,1,z4)}
B=tuple(sorted([f(*(p[v] for v in t)) for p,j in [(p1,1),(p2,1),(p3,2)]
                for t in G if not (0 in t and j in t)]+list(AB)))
def eligible(F,crit): return tuple(t for t in F if not crit.intersection(t))
def geom(F,b):
    assert len(set(F))==len(F) and all(t==tuple(sorted(set(t))) and len(t)==3 for t in F)
    E=Counter(e for t in F for e in combinations(t,2))
    V=set().union(*F)
    assert max(E.values())==2 and len(V)-len(E)+len(F)==(1 if b else 2)
    boundary=[e for e,w in E.items() if w==1]
    assert len(boundary)==b
    def connected(edges,cycle):
        d=defaultdict(set)
        for u,v in edges: d[u].add(v); d[v].add(u)
        assert all(len(q) in (1,2) for q in d.values())
        assert sum(len(q)==1 for q in d.values())==(0 if cycle else 2)
        todo=[next(iter(d))]; seen=set(todo)
        while todo:
            ns=d[todo.pop()]-seen
            todo.extend(ns); seen.update(ns)
        assert len(seen)==len(d)
    if b: connected(boundary,True)
    rim={v for e in boundary for v in e}
    for v in V:
        connected([tuple(w for w in t if w!=v) for t in F if v in t],v not in rim)
    return len(V),len(E),len(F)
def slits():
    for v in sorted(K):
        L=defaultdict(set)
        for t in G:
            if v in t:
                a,b=set(t)-{v}; L[a].add(b); L[b].add(a)
        r=[min(L)]
        r.append(min(L[r[0]]))
        while len(r)<4: r.append(next(iter(L[r[-1]]-{r[-2]})))
        assert len(set(r))==len(L)==4 and r[0] in L[r[-1]]
        for i in range(2):
            x,w,y=r[i],r[i+1],r[(i+2)%4]
            F=tuple(sorted(f(*(14 if j==v and w in t else j for j in t)) for t in G))
            yield (x,v,y),F,eligible(F,K|{14})
def guarded():
    Q=set(B)-AB
    return tuple(sorted(Q|{f(0,z1,36),f(1,z1,36)})),eligible(sorted(Q),BK)
def neighborhoods(F):
    N=[set() for _ in range(1+max(max(t) for t in F))]
    for t in F:
        for a,b in combinations(t,2): N[a].add(b); N[b].add(a)
    return tuple(tuple(sorted(ns)) for ns in N)
def check(N,H,mask,c):
    ns=[list(q) for q in N]; col=list(c)
    for i in sorted(mask):
        t=H[i]
        miss=set(range(4))-{c[v] for v in t}
        assert len(miss)==1
        for v in t: ns[v].append(len(ns))
        ns.append(t); col.append(miss.pop())
    assert all(len({col[w] for w in q})>=min(3,len(q)) for q in ns)
class Oracle:
    def __init__(self,n):
        self.n=n; self.s=Solver(name="g4"); self.last=4*n
        self.R={}; self.T={}
        for v in range(n):
            xs=[self.X(v,k) for k in range(4)]
            self.s.add_clause(xs)
            for x,y in combinations(xs,2): self.s.add_clause([-x,-y])
        self.s.add_clause([self.X(0,0)])
    def X(self,v,k): return 1+4*v+k
    def new(self):
        self.last+=1
        return self.last
    def rain(self,t):
        if t not in self.R:
            r=self.R[t]=self.new()
            for u,v in combinations(t,2):
                for k in range(4): self.s.add_clause([-r,-self.X(u,k),-self.X(v,k)])
        return self.R[t]
    def demand(self,q):
        if q not in self.T:
            d=self.T[q]=self.new()
            if q:
                for small in combinations(range(4),min(3,len(q))-1):
                    self.s.add_clause([-d]+[self.X(v,k) for v in q for k in range(4) if k not in small])
        return self.T[q]
    def solve(self,lits):
        if not self.s.solve(assumptions=sorted(set(lits))): return None
        m=set(self.s.get_model())
        return tuple(next(k for k in range(4) if self.X(v,k) in m) for v in range(self.n))
def profile(N,H,c):
    return ({i for i,t in enumerate(H) if len({c[v] for v in t})==3},
            {v for v,q in enumerate(N) if len({c[w] for w in q})<min(3,len(q))})
def exhaust(F,H,o=None):
    N=neighborhoods(F); n=len(N); h=len(H); allm=set(range(h))
    inc=[{i for i,t in enumerate(H) if v in t} for v in range(n)]
    own=o is None
    if own: o=Oracle(n)
    assert n==o.n
    R=[o.rain(t) for t in H]; T=[o.demand(q) for q in N]
    ws=[]
    try:
        c=o.solve(R+T)
        if c is not None:
            rain,ds=profile(N,H,c)
            assert rain==allm and not ds
            check(N,H,allm,c)
            return [(c,rain,ds)],None
        with Solver(name='g4') as outer:
            W=[i+1 for i in range(h)]; U=[h+v+1 for v in range(n)]
            for v in range(n):
                outer.add_clause([U[v]]+[W[i] for i in inc[v]])
                for i in inc[v]: outer.add_clause([-U[v],-W[i]])
            while outer.solve():
                om=set(outer.get_model())
                M=allm if not ws else {i for i,w in enumerate(W) if w in om}
                rr=[R[i] for i in M]; tt=[T[v] for v in range(n) if inc[v].isdisjoint(M)]
                for wanted in (R+tt,rr+T,rr+tt):
                    c=o.solve(wanted)
                    if c is not None: break
                if c is None: return ws,sorted(M)
                def keep(c):
                    rain,ds=profile(N,H,c)
                    return {R[i] for i in rain}|{T[v] for v in range(n) if v not in ds}
                fixed=keep(c)
                for lit in T+R:
                    if lit not in fixed:
                        cp=o.solve(fixed|{lit})
                        if cp is not None:
                            c=cp; new=keep(c); assert fixed<new; fixed=new
                rain,ds=profile(N,H,c)
                assert M<=rain and all(inc[v]&M for v in ds)
                check(N,H,M,c); ws.append((c,rain,ds))
                outer.add_clause([W[i] for i in allm-rain]+[U[v] for v in ds])
        return ws,None
    finally:
        if own: o.s.delete()
def patches(maxk):
    et=defaultdict(list)
    for i,t in enumerate(B):
        for e in combinations(t,2): et[e].append(i)
    assert all(len(z)==2 for z in et.values())
    adj=[{j for e in combinations(t,2) for j in et[e] if j!=i} for i,t in enumerate(B)]
    pats={(i,) for i in range(len(B))}
    for k in range(1,maxk+1):
        yield k,sorted(pats)
        if k==maxk: break
        nxt=set()
        for P in pats:
            vs=set().union(*(B[i] for i in P))
            for j in set.union(*(adj[i] for i in P))-set(P):
                if len(vs.intersection(B[j]))==2:
                    nxt.add(tuple(sorted(P+(j,))))
        pats=nxt
def cut(P):
    S=set(P); F=tuple(t for i,t in enumerate(B) if i not in S)
    return F,eligible(F,BK)
'''
p=Path("puncture_exact_census_v2_6f2a.py")
if p.exists(): assert p.read_text()==src
else:
    with p.open("x") as h: h.write(src)
exec(compile(src,str(p),"exec"))
print("spheres (V,E,F):",geom(G,0),geom(B,0),"B critical",sorted(BK),flush=True)
for label,F,H in list(slits())+[("guarded ab",*guarded())]:
    geom(F,4)
    ws,bad=exhaust(F,H)
    print(label,"eligible",len(H),"masks",1<<len(H),"witnesses",len(ws),
          "first",''.join(map(str,ws[0][0])) if ws else None,
          "rejection",None if bad is None else [H[i] for i in bad],flush=True)
    if bad is not None: break
else:
    o=Oracle(36)
    try:
        for k,ps in patches(7):
            print("B polygonal dual trees of size",k,":",len(ps),flush=True)
            if k!=2: continue
            hist=Counter(); masks=0; hardest=(0,None)
            for P in ps:
                F,H=cut(P); geom(F,k+2)
                ws,bad=exhaust(F,H,o)
                if bad is not None:
                    print("REJECTION removed",[B[i] for i in P],"tips",[H[i] for i in bad],flush=True)
                    break
                hist[len(ws)]+=1; masks+=1<<len(H)
                if len(ws)>hardest[0]: hardest=(len(ws),[B[i] for i in P])
            print("single-edge census:",sorted(hist.items()),"masks",masks,"hardest",hardest,flush=True)
            if bad is not None: break
    finally: o.s.delete()
```
