```python
from itertools import combinations
from collections import Counter
from threading import Timer
from time import monotonic
import hashlib
from pysat.solvers import Solver
from pysat.formula import IDPool
from pysat.card import CardEnc,EncType
import networkx as nx

V=range(20); P=range(10); Q=range(10,20)
L={(0,11),(0,12),(0,13),(1,10),(2,10),(3,10),(4,14)}
F={(11,6),(12,0),(16,1),(10,2)}
X0,T0={0,11,12},{13,15}
Y1,T1={1,2,10},{3,5}
def allowed(u,v):
    return (u!=v and (u not in X0 or v in X0|T0 or (u,v)==(11,6))
            and (v not in Y1 or u in Y1|T1 or (u,v)==(16,1))
            and (u!=11 or v>=10 or v==6) and (v!=1 or u<10 or u==16))
H={(u,v) for u in Q for v in P if allowed(u,v)}
I={(u,v) for B in (P,Q) for u in B for v in B if allowed(u,v)}
assert F<=H
# Full outdegree at q2 and full indegree at p2 force the two non-planted edges in F.
assert {v for u,v in L|I|H if u==12}=={0,11,13,15}
assert {u for u,v in L|I|H if v==2}=={1,3,5,10}
pin={(11,6),(16,1)}
D=[(1<<20)-1-sum(1<<j for j in c) for d in range(3) for c in combinations(V,d)]
def masks(E): return [sum(1<<v for x,v in E if x==u) for u in V]
def walk(g,r,A):
    R=1<<r; w=R
    while w:
        b=w&-w; w-=b
        z=g[b.bit_length()-1]&A&~R
        R|=z; w|=z
    return R
def failures(E):
    G=[masks(E),masks({(v,u) for u,v in E})]; fail=set()
    for A in D:
        r=(A&-A).bit_length()-1
        for j,g in enumerate(G):
            Z=walk(g,r,A)
            if Z!=A: fail.add((j,Z))
    return fail

class Model:
    def __init__(self,test,pack,forest):
        self.test=test; self.forest=forest
        self.cn=[]; self.s=Solver(name='g4'); self.p=IDPool()
        self.a={e:self.p.id() for e in sorted(L|H|I)}
        self.seen=set(); self.cy=0
        for e in sorted(L|F): self.add([self.a[e]])
        for i in V:
            for j,d in [(0,3+(i>=10)),(1,4-(i>=10))]:
                self.card([x for e,x in self.a.items() if e[j]==i],d,'eq')
        blocks={}
        for e in sorted(test-pin):
            u,v=e; z=self.a[e]
            X,Y,S=([self.p.id() for _ in V] for a in range(3))
            self.add([-z,X[u]]); self.add([-z,Y[v]])
            for i in V:
                self.add([-z,X[i],Y[i],S[i]])
                for b,c in combinations([X[i],Y[i],S[i]],2): self.add([-b,-c])
                for B in (X,Y,S): self.add([-B[i],z])
            self.card(S,2,'le')
            for (i,j),a in self.a.items():
                if (i,j)!=e: self.add([-X[i],-Y[j],-a])
            blocks[e]=(X,Y)
        if pack:
            for e,f in combinations(blocks,2):
                for j in (0,1):
                    if e[j]==f[j]:
                        for b,c in zip(blocks[e][1-j],blocks[f][1-j]): self.add([-b,-c])
            for e,(X,Y) in blocks.items():
                if e[1]==6:
                    for i in X0: self.add([-X[i]])
                if e[0]==16:
                    for i in Y1: self.add([-Y[i]])
    def add(self,c): self.cn.append(c); self.s.add_clause(c)
    def card(self,l,b,op):
        if (op=='ge' and b<=0) or (op=='le' and b>=len(l)): return
        if not 0<=b<=len(l): self.add([]); return
        for c in {'eq':CardEnc.equals,'ge':CardEnc.atleast,'le':CardEnc.atmost}[op](
            lits=l,bound=b,vpool=self.p,encoding=EncType.seqcounter).clauses: self.add(c)
    def expand(self,j,Z):
        self.seen.add((j,Z)); opts=[]; req=min(3,20-Z.bit_count())
        for v in V:
            if Z>>v&1: continue
            es=[(v,u) if j else (u,v) for u in V if Z>>u&1]
            if any(e in F|L for e in es): req-=1; continue
            ls=[self.a[e] for e in es if e in self.a]
            if len(ls)==1: opts+=ls
            elif ls:
                z=self.p.id(); self.add([-z]+ls); opts.append(z)
        self.card(opts,req,'ge')
    def solve(self,sec):
        end=monotonic()+sec; calls=0
        while monotonic()<end:
            tm=Timer(max(.02,end-monotonic()),self.s.interrupt); tm.daemon=True; tm.start()
            try: ans=self.s.solve_limited(expect_interrupt=True)
            finally: tm.cancel(); tm.join(); self.s.clear_interrupt()
            if ans is not True: return ans,calls
            calls+=1
            M=set(self.s.get_model()); E={e for e,a in self.a.items() if a in M}
            B=failures(E)-self.seen
            for j,Z in sorted(B): self.expand(j,Z)
            cycles=[]
            if self.forest:
                G=nx.Graph(); G.add_edges_from(sorted(E&H))
                cycles=nx.cycle_basis(G)
                for c in cycles:
                    self.add([-self.a[max(x,y),min(x,y)] for x,y in zip(c,c[1:]+c[:1])])
                self.cy+=len(cycles)
            if not (cycles or B):
                assert not failures(E)
                g=masks(E); witnessed={}
                for u,v in sorted(E&H):
                    g[u]^=1<<v
                    for A in D:
                        if A>>u&1 and A>>v&1 and not (walk(g,u,A)>>v&1):
                            witnessed[u,v]=[i for i in V if not A>>i&1]; break
                    g[u]^=1<<v
                assert E&self.test<=witnessed.keys()
                print('SAT heavy',len(E&H),'witnesses',witnessed,'masks',masks(E),flush=True)
                return True,calls
        return None,calls

def replay(cn,end):
    with Solver(name='g4',bootstrap_with=cn,with_proof=True) as s:
        tm=Timer(max(.01,end-monotonic()),s.interrupt); tm.daemon=True; tm.start()
        try: ans=s.solve_limited(expect_interrupt=True)
        finally: tm.cancel(); tm.join()
        if ans is not False: return 'fresh solver incomplete'
        log=s.get_proof() or []
    digest=hashlib.sha256(); n=0
    with Solver(name='g3',bootstrap_with=cn) as chk:
        for line in log+['0']:
            if monotonic()>end: return ('replay timeout',n,len(log))
            if line.startswith('d'): continue
            a=list(map(int,line.split())); assert a.pop()==0
            ok,_=chk.propagate(assumptions=[-x for x in a])
            if ok: return ('not verified by RUP',n,len(log))
            chk.add_clause(a); n+=1
            digest.update((' '.join(map(str,a))+' 0\n').encode())
            if not a: return ('RUP verified',n,digest.hexdigest())
    raise AssertionError

near={e for e in H if e in F or e[0] in {10,16} or e[1] in {0,6}}
experiments=[
    ('implicit cuts only',F,False,False,6),
    ('companions and heads 0,6', {e for e in near if e in F or e[1] in {0,6}},False,False,14),
    ('all neighbors; no packing or forest',near,False,False,68),
    ('all neighbors; forest only',near,False,True,48),
    ('all neighbors; packing and forest',near,True,True,60)]
endall=monotonic()+275
for label,test,pack,forest,sec in experiments:
    m=Model(test,pack,forest); ans,c=m.solve(min(sec,max(0,endall-monotonic()-22)))
    print(label,'eligible heavy obligations',len(test),'answer',ans,'separation rounds',c,
          'expansion and cycle cuts',len(m.seen),m.cy,'final clauses',len(m.cn),flush=True)
    m.s.delete()
    if ans is False:
        print('independent final CNF check',replay(m.cn,min(endall,monotonic()+65)),flush=True)
        break
```
