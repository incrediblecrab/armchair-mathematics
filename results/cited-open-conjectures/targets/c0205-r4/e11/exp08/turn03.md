```python
from itertools import combinations
from collections import Counter
from time import monotonic
from threading import Timer
import networkx as nx
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool

V=range(20); P=range(10); Q=range(10,20)
Dels=[frozenset(s) for k in range(3) for s in combinations(V,k)]
anchors={
'bag':[1044,2072,131075,22,11,33344,66080,4384,704,416,28680,13316,19457,18689,8722,852000,655496,327812,688192,295232],
'star':[14336,1284,1154,1030,17024,134,56,104,536,385,262188,45120,43009,33089,69680,720897,541186,802880,197136,395520]}
def masks(E):
    return [sum(1<<v for x,v in E if x==u) for u in V]
def unpack(m):
    return {(u,v) for u in V for v in V if m[u]>>v&1}
def template(t):
    L=({(5*b+i,10+5*(b^(i==2))+i) for b in (0,1) for i in range(3)}
       if t=='bag' else {(0,11),(0,12),(0,13),(1,10),(2,10),(3,10),(4,14)})
    F=set() if t=='bag' else {(11,6),(12,0),(16,1),(10,2)}
    I={(u,v) for B in (P,Q) for u in B for v in B if u!=v}
    H={(u,v) for u in Q for v in P}
    if t=='bag': I={e for e in I if e[0]//5==e[1]//5}
    else:
        def ok(u,v):
            return ((u not in {0,11,12} or v in {0,11,12,13,15} or (u,v)==(11,6))
                and (v not in {1,2,10} or u in {1,2,3,5,10} or (u,v)==(16,1)))
        I={e for e in I if ok(*e)}
        H={e for e in H if ok(*e) and (e in F or (e[0] not in {11,12} and e[1] not in {1,2}))}
    return L,F,I,H

def walk(g,r,S):
    R={r}; stack=[r]
    while stack:
        u=stack.pop()
        for v in g[u]-R-S:
            R.add(v); stack.append(v)
    return R
def graphs(E):
    g=[set() for _ in V]; h=[set() for _ in V]
    for u,v in E: g[u].add(v); h[v].add(u)
    return g,h
def fails(E):
    g,h=graphs(E)
    for S in Dels:
        r=next(i for i in V if i not in S)
        for rev,a in enumerate((g,h)):
            R=walk(a,r,S)
            if len(R)+len(S)<20: yield rev,frozenset(R),S
def cert(E):
    assert not list(fails(E))
    g,h=graphs(E); W={}
    for u,v in sorted(E):
        g[u].remove(v)
        for S in Dels:
            if u in S or v in S: continue
            R=walk(g,u,S)
            if v not in R:
                assert [(x,y) for x,y in E if x in R and y not in R|S]==[(u,v)]
                W[u,v]=[sorted(S),sorted(R)]; break
        g[u].add(v)
    heavy={(u,v) for u,v in E if u>=10>v}
    assert E-heavy<=W.keys()
    return len(heavy&W.keys()),W

class Test:
    def __init__(self,t,fixedH=None,mode=None):
        L,F,I,H=template(t)
        if fixedH is not None:
            assert F<=fixedH<=H
            H=F=set(fixedH)
        self.fixed=L|F; self.H=H; self.var=fixedH is None
        self.t=t; self.s=Solver(name='g4'); self.p=IDPool()
        self.a={e:self.p.id() for e in sorted(L|H|I)}
        for e in self.fixed: self.cl(self.a[e])
        for v in V:
            for j,d in [(0,3+(v>=10)),(1,4-(v>=10))]:
                self.card([x for e,x in self.a.items() if e[j]==v],'eq',d)
        if self.var and t=='bag':
            for b in range(4):
                self.card([self.a[e] for e in sorted(H) if any(v//5==b for v in e)],'eq',8)
        if mode=='inbag': heavy=[e for e in H if e[1]<5]
        elif mode=='planted-neighbors':
            heavy=[e for e in H if e in F or e[0] in {10,16} or e[1] in {0,6}]
        else: heavy=H
        self.on={}; self.xy={}; self.seen=set(); self.cyc=0
        for e in sorted(heavy):
            u,v=e
            z=(self.a[e] if self.var else self.p.id()); self.on[e]=z
            X,Y,S=([self.p.id() for _ in V] for j in range(3))
            self.xy[e]=(X,Y)
            self.cl(-z,X[u]); self.cl(-z,Y[v])
            for i in V:
                self.cl(-z,X[i],Y[i],S[i]); self.cl(-X[i],-Y[i])
                self.cl(-X[i],-S[i]); self.cl(-Y[i],-S[i])
                for B in (X,Y,S): self.cl(-B[i],z)
            self.card(S,'le',2)
            for f,a in self.a.items():
                if f!=e: self.cl(-X[f[0]],-Y[f[1]],-a)
        for e,f in combinations(self.on,2):
            for j in (0,1):
                if e[j]==f[j]:
                    for a,b in zip(self.xy[e][1-j],self.xy[f][1-j]): self.cl(-a,-b)
    def cl(self,*ls): self.s.add_clause(list(ls))
    def card(self,lits,op,b,gate=None):
        if (op=='ge' and b<=0) or (op=='le' and b>=len(lits)): return
        if b<0 or b>len(lits):
            self.cl(*([] if gate is None else [-gate])); return
        cs={'eq':CardEnc.equals,'ge':CardEnc.atleast,'le':CardEnc.atmost}[op](
            lits=lits,bound=b,vpool=self.p,encoding=EncType.seqcounter).clauses
        for c in cs: self.s.add_clause(c if gate is None else [-gate]+c)
    def exp(self,rev,U):
        if (rev,U) in self.seen: return
        self.seen.add((rev,U))
        b=min(3,20-len(U)); lits=[]
        for v in set(V)-U:
            es=[(v,u) if rev else (u,v) for u in U]
            if any(e in self.fixed for e in es): b-=1; continue
            q=[self.a[e] for e in es if e in self.a]
            if len(q)==1: lits+=q
            elif q:
                z=self.p.id(); self.cl(-z,*q); lits.append(z)
        self.card(lits,'ge',b)
    def solve(self,ass,sec):
        end=monotonic()+sec
        while monotonic()<end:
            timer=Timer(max(.01,end-monotonic()),self.s.interrupt)
            timer.daemon=True; timer.start()
            try: ans=self.s.solve_limited(assumptions=ass,expect_interrupt=True)
            finally: timer.cancel(); timer.join(); self.s.clear_interrupt()
            if ans is not True: return ans,None
            M=set(self.s.get_model())
            E={e for e,a in self.a.items() if a in M}
            bad=False
            if self.var:
                G=nx.Graph(); G.add_edges_from(E&self.H)
                for c in nx.cycle_basis(G):
                    ls=[-self.a[max(x,y),min(x,y)] for x,y in zip(c,c[1:]+c[:1])]
                    self.cl(*ls); self.cyc+=1; bad=True
            for rev,U,S in fails(E):
                self.exp(rev,U); bad=True
            if not bad: return True,E
        return None,None
    def goal(self,k):
        if k==len(self.on): return list(self.on.values())
        z=self.p.id(); self.card(list(self.on.values()),'ge',k,z)
        return [z]

for t,m in anchors.items():
    E=unpack(m); H={e for e in E if e[0]>=10>e[1]}
    s=Test(t,H)
    lo,_=cert(E); hi=len(H); tried=[]
    for i in range(12):
        if lo==hi: break
        d=hi if i==0 else (lo+hi+1)//2
        ans,G=s.solve(s.goal(d),12)
        tried.append((d,ans))
        if ans is None:
            if i==0: continue
            break
        if ans:
            lo,W=cert(G); assert lo>=d
            E=G
            if lo==len(H): print("COUNTEREXAMPLE",t,masks(E),W,flush=True)
        else: hi=d-1
    print(t,'fixed forest',sorted(H),'threshold/results',tried,'optimum interval',(lo,hi),
          'expansion cuts',len(s.seen),'attainer',masks(E),flush=True)
    s.s.delete()
for t,mode in [('bag','inbag'),('star','planted-neighbors')]:
    s=Test(t,mode=mode)
    ans,E=s.solve([],38)
    print(t,mode,'VARIABLE forest relaxation',ans,'cycle and expansion cuts',s.cyc,len(s.seen),flush=True)
    if ans:
        n,W=cert(E)
        print('simultaneous actual heavy witnesses',n,'heavy total',len(E&s.H),'row masks',masks(E),flush=True)
        if n==len(E&s.H): print("COUNTEREXAMPLE",W,flush=True)
    s.s.delete()
```
