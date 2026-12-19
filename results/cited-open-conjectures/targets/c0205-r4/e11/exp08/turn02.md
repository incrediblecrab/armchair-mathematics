```python
from pathlib import Path
w = Path("/tmp/digraph320-ih304xth")
src = r'''
from experiment import *
from pysat.solvers import Solver
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType
from itertools import chain
import time, json

class Search:
    def __init__(self,t,A=None,which=None):
        self.t=t
        L,F,I,H=template(t)
        if A is not None:
            assert F<=A<=H
            H=F=set(A)
        self.pos=L|I|H
        self.fixed=L|F
        self.pool=IDPool()
        self.s=Solver(name='g4')
        self.a={e:self.new() for e in sorted(self.pos)}
        self.cuts=set()
        for e in self.fixed: self.cl(self.a[e])
        for v in V:
            for j,d in [(0,3+(v>=10)),(1,4-(v>=10))]:
                self.card([x for e,x in self.a.items() if e[j]==v],'eq',d)
        if t=='bag' and A is None:
            for b in range(4):
                self.card([self.a[u,v] for u,v in sorted(H) if b in (bag[u],bag[v])],'eq',8)
        self.on={}; self.xy={}
        for e in sorted(H if which is None else which):
            u,v=e
            z=self.new(); self.on[e]=z
            self.cl(-z,self.a[e])
            X,Y,S=([self.new() for _ in V] for j in range(3))
            self.xy[e]=(X,Y)
            self.cl(-z,X[u]); self.cl(-z,Y[v])
            for i in V:
                self.cl(-z,X[i],Y[i],S[i]); self.cl(-X[i],-Y[i])
                self.cl(-X[i],-S[i]); self.cl(-Y[i],-S[i])
                self.cl(-X[i],z); self.cl(-Y[i],z); self.cl(-S[i],z)
            self.card(S,'le',2)
            for f,a in self.a.items():
                if f!=e: self.cl(-X[f[0]],-Y[f[1]],-a)
        for e,f in combinations(self.on,2):
            for j in (0,1):
                if e[j]==f[j]:
                    U=self.xy[e][1-j]; W=self.xy[f][1-j]
                    for i in V: self.cl(-U[i],-W[i])
    def new(self): return self.pool.id()
    def cl(self,*ls): self.s.add_clause(list(ls))
    def card(self,lits,op,b,gate=None):
        m=len(lits)
        if (op=='ge' and b<=0) or (op=='le' and b>=m): return
        if b<0 or b>m: self.cl(*([] if gate is None else [-gate])); return
        enc={'eq':CardEnc.equals,'ge':CardEnc.atleast,'le':CardEnc.atmost}[op](
            lits=lits,bound=b,vpool=self.pool,encoding=EncType.seqcounter)
        for c in enc.clauses: self.s.add_clause(c if gate is None else [-gate]+c)
    def atleast(self,d):
        z=self.new(); self.card(list(self.on.values()),'ge',d,z); return z
    def add_exp(self,U,rev):
        U=frozenset(U)
        if (U,rev) in self.cuts: return
        self.cuts.add((U,rev))
        req=min(3,20-len(U))
        forced=0; opt=[]
        for v in set(V)-U:
            es=[(v,u) if rev else (u,v) for u in U]
            if any(e in self.fixed for e in es):
                forced+=1; continue
            ls=[self.a[e] for e in es if e in self.a]
            if len(ls)==1: opt+=ls
            elif ls:
                z=self.new(); self.cl(-z,*ls); opt.append(z)
        self.card(opt,'ge',req-forced)
    def solve(self,ass,limit=5000,deadline=None,strong=False):
        while deadline is None or time.monotonic()<deadline:
            self.s.conf_budget(limit)
            ans=self.s.solve_limited(assumptions=ass)
            if ans is not True: return ans,None
            M=set(self.s.get_model())
            E={e for e,a in self.a.items() if a in M}
            if not strong: return True,E
            before=len(self.cuts)
            for rev in (False,True):
                g=adj({(v,u) for u,v in E} if rev else E)
                for root in (0,1,2):
                    test=alive[root]
                    for j in range(root): test &= ~alive[j]
                    R=reach(g,root,test)
                    bad=0
                    for v in V: bad|=test&alive[v]&~R[v]
                    while bad:
                        low=bad&-bad; bad-=low
                        U=[v for v in V if R[v]&low]
                        self.add_exp(U,rev)
            if len(self.cuts)==before:
                assert evaluate(E,set())[0]==211
                return True,E
        return None,None
    def close(self): self.s.delete()

def masks(E): return [sum(1<<v for x,v in E if x==u) for u in V]
def unpack(m): return {(u,v) for u in V for v in V if m[u]>>v&1}
anchors={
'bag':[1044,2072,131075,22,11,33344,66080,4384,704,416,28680,13316,19457,18689,8722,852000,655496,327812,688192,295232],
'star':[14336,1284,1154,1030,17024,134,56,104,536,385,262188,45120,43009,33089,69680,720897,541186,802880,197136,395520]}
def run():
    for t in anchors:
        E=unpack(anchors[t]); A={(u,v) for u,v in E if u in Q and v in P}
        n,W=evaluate(E,A)
        s=Search(t,A)
        deadline=time.monotonic()+48
        low=len(W); high=len(A)
        best=E
        while high>low and time.monotonic()<deadline:
            d=(high+low+1)//2
            ans,G=s.solve([s.atleast(d)],25000,deadline,True)
            if ans is None:
                print(t,'inconclusive threshold',d,flush=True); break
            if ans:
                n,Z=evaluate(G,A); assert n==211 and len(Z)>=d
                low=len(Z); best=G
            else: high=d-1
        print(t,'anchor forest',sorted(A),'exact optimum interval',(low,high),
              'separated expansion constraints',len(s.cuts),'attainer',masks(best),flush=True)
        s.close()
    for t in anchors:
        L,F,I,H=template(t); rng=random.Random(851+(t=='bag'))
        out=Counter(); cores=Counter()
        deadline=time.monotonic()+53
        while sum(out.values())<140 and time.monotonic()<deadline:
            A=forest(t,F,H,rng)
            if A is None or complete(t,L,A,I,rng) is None: continue
            s=Search(t,A)
            ass=list(s.on.values())
            z,G=s.solve(ass,3500,deadline,True)
            out[str(z)]+=1
            if z is False: cores[len(s.s.get_core() or [])]+=1
            elif z:
                n,W=evaluate(G,A)
                assert n==211 and len(W)==len(A)
                print("CANDIDATE",t,masks(G),W,flush=True); s.close(); break
            s.close()
        print(t,'fixed forest simultaneous-witness tests',dict(out),'unsat assumption core sizes',sorted(cores.items()),flush=True)
if __name__=='__main__': run()
'''
(w/"cutsat.py").write_text(src)
import sys
sys.path.insert(0,str(w))
exec(compile(src,str(w/"cutsat.py"),"exec"))
```
