```python
from itertools import combinations as C, combinations_with_replacement as CW, product
from collections import Counter
from functools import lru_cache
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType
import time, shutil

def bits(m):
    while m:
        b=m&-m
        yield b.bit_length()-1
        m-=b

def comp(A,S):
    B=F=S&-S
    while F:
        z=0
        for v in bits(F): z|=A[v]
        F=z&S&~B; B|=F
    return B

def paths(A,k,lim=0):
    out=[]
    def go(p,W):
        if len(p)==k:
            if p[0]<p[-1]: out.append(p)
            return
        v=p[-1]
        for w in bits(A[v]&W):
            go(p+(w,),W&~A[v]&~(1<<w))
            if lim and len(out)>=lim: break
    for v in range(len(A)):
        go((v,),((1<<len(A))-1)^(1<<v))
        if lim and len(out)>=lim: break
    return out

def guard(A,R):
    while R:
        U=comp(A,R); R^=U
        while U&(U-1):
            for x in bits(U):
                N=(A[x]|1<<x)&U
                if any(N&~(A[y]|1<<y)==0 for y in bits(N^(1<<x))):
                    U^=1<<x; break
            else: return False
    return True

def trap(A,t,territory):
    N=[m|1<<v for v,m in enumerate(A)]
    P=list(CW(range(len(A)),t)); idx={p:i for i,p in enumerate(P)}
    M=[{idx[tuple(sorted(q))] for q in product(*(bits(N[v]) for v in p))} for p in P]
    T=[]
    for p in P:
        m=territory
        for v in p: m&=~N[v]
        T.append(m)
    while True:
        @lru_cache(None)
        def reply(m):
            s=0
            for v in bits(m): s|=N[v]
            return s
        D=list(map(reply,T)); U=T[:]
        for i,js in enumerate(M):
            for j in js:
                U[i]&=D[j]
                if not U[i]: break
        if U==T: return T
        T=U

# A single stationary guard v confines the robber to a component R of G-N[v].
# By the minimum-order/uniqueness theorem for 3 cops, if |R|<=10 and two
# roaming cops cannot win on R, then R is the Petersen graph. Test every
# possible trace of a neighbor x of v that meets R; neither other components
# nor other external edges are needed by a winning strategy on these vertices.
K=list(C(range(5),2))
P=[sum(1<<j for j,q in enumerate(K) if not set(p)&set(q)) for p in K]
aux=Counter()
for m in range(1,1024):
    A=[z|((1<<10) if m&(1<<i) else 0) for i,z in enumerate(P)]+[m|1<<11,1<<10]
    if paths(A,6,1): continue
    aux["P6_free"]+=1
    if guard(A,1023^m): aux["two_fixed_guards_win"]+=1
    elif not all(trap(A,2,1023)): aux["two_roamers_win"]+=1
    else: aux["unexcluded"]+=1
print("Petersen residual, 1023 nonempty labelled connector masks:",dict(aux),
      "geng:",shutil.which("geng") or shutil.which("nauty-geng"),flush=True)
minR=10 if aux["unexcluded"] else 11

class Search:
    def var(self): self.top+=1; return self.top
    def add(self,*l):
        s=set(l)
        if 1 in s or any(-v in s for v in s): return
        s.discard(-1); self.s.add_clause(list(s))
    def both(self,*l):
        s=set(l); s.discard(1)
        if -1 in s or any(-v in s for v in s): return -1
        if not s: return 1
        if len(s)==1: return s.pop()
        v=self.var()
        for x in s: self.add(-v,x)
        self.add(v,*(-x for x in s)); return v
    def bound(self,X,k,least=True,g=1):
        X=list(X); k-=X.count(1); X=[v for v in X if abs(v)>1]
        if (least and k<=0) or (not least and k>=len(X)): return
        if (least and k>len(X)) or (not least and k<0): self.add(-g); return
        f=CardEnc.atleast if least else CardEnc.atmost
        z=f(X,bound=k,top_id=self.top,encoding=EncType.seqcounter)
        self.top=max(self.top,z.nv)
        for c in z.clauses: self.add(-g,*c)
    def lex(self,L,R):
        g=1
        for a,b in zip(L,R):
            if a==b: continue
            self.add(-g,-a,b)
            v=self.var(); self.add(-g,a,b,v); self.add(-g,-a,-b,v); g=v
    def __init__(self,n,h):
        self.n=n; self.top=1; self.s=Solver(name="cadical195"); self.s.add_clause([1])
        self.Z=Counter(); V=self.V=range(n); base=5+h; self.free=[]
        self.F=(1<<n)-1; E=self.E=[[-1]*n for _ in V]
        for i,j in C(V,2):
            if j<5: e=1 if j-i in (1,4) else -1
            elif 5<=i<j<base: e=1 if j-i in (1,h-1) else -1
            elif i in (0,2) and 5<=j<base: e=-1
            else: e=self.var(); self.free.append(e)
            E[i][j]=E[j][i]=e
        L=[E[i][5+j] for j in range(h) for i in (1,3,4)]
        for t in range(h):
            for d in (-1,1):
                for I in [(1,3,4),(1,4,3)]:
                    self.lex(L,[E[i][5+(t+d*j)%h] for j in range(h) for i in I])
        for x in range(base,n-1):
            I=[i for i in V if i not in (x,x+1)]
            self.lex([E[x][i] for i in I],[E[x+1][i] for i in I])
        for i in V: self.bound(E[i],n-minR-1,False)
        G=self.G={}
        for a,b in C(V,2):
            W=G[a,b]=[self.both(-E[a][i],-E[b][i]) if i not in (a,b) else -1 for i in V]
            self.bound(W,4)
        for a,b,c in C(V,3):
            self.add(*(self.both(G[a,b][i],-E[c][i]) for i in V if i not in (a,b,c)))
        for j in range(1,5):
            p=tuple(sorted((j,(j+2)%5))); W=G[p]
            I=[i for i in range(5,n) if W[i]!=-1]; q={i:self.var() for i in I}
            self.bound(q.values(),4); self.bound(q.values(),6,False)
            for i in I:
                self.add(-q[i],W[i])
                adj=[self.both(q[x],E[i][x]) for x in I if x!=i]
                self.bound(adj,2,True,q[i]); self.bound(adj,2,False,q[i])
            for i,x,y in C(I,3): self.add(-q[i],-q[x],-q[y],-E[i][x],-E[i][y],-E[x][y])
        cuts=set()
        def visit(p,L,t):
            if len(p)==6:
                if p[0]<p[-1]: cuts.add(tuple(sorted(L)))
                return
            for y in V:
                u=t+(y>=base)
                if u>2 or y in p: continue
                new=L[:]
                for i,x in enumerate(p):
                    d=-E[x][y] if i==len(p)-1 else E[x][y]
                    if d==1: break
                    if d!=-1: new.append(d)
                else:
                    if len(new)<=(14,9,7)[u]: visit(p+(y,),new,u)
        visit((),[],0)
        self.s.append_formula(cuts); self.Z["pre_P6"]=len(cuts)

    def cutguard(self,A,p,R):
        E=self.E; S=R; needed=set()
        while S:
            for v in bits(S):
                N=A[v]&S
                if all(N&~(A[x]|1<<x)==0 for x in bits(N)): break
            else:
                self.add(*(self.G[p][i] if not R&(1<<i) else -self.G[p][i] for i in self.V),
                         *(-E[i][j] if A[i]&(1<<j) else E[i][j] for i,j in C(bits(R),2)))
                return
            S^=1<<v
            for x in bits(S&~N): needed.add(E[v][x])
            for x,y in C(bits(N),2): needed.add(-E[x][y])
        self.add(*(self.G[p][i] for i in self.V if not R&(1<<i)),*needed)

    def run(self,end):
        E=self.E; F=self.F; V=self.V
        while time.monotonic()<end:
            if not self.s.solve(): return "EXHAUSTED"
            m={x for x in self.s.get_model() if x>0}
            A=[sum(1<<j for j in V if E[i][j] in m) for i in V]
            self.Z["models"]+=1; S=comp(A,F)
            if S!=F:
                self.add(*(E[i][j] for i in bits(S) for j in bits(F^S)))
                self.Z["disc"]+=1; continue
            ps=paths(A,6,60)
            if ps:
                for q in ps:
                    self.add(*(-E[x][y] if j==i+1 else E[x][y] for i,x in enumerate(q)
                               for j,y in enumerate(q) if i<j))
                self.Z["P6"]+=1; self.Z["lazy_P6"]+=len(ps); continue
            win=False
            for a,b in self.G:
                R=F&~(A[a]|A[b]|1<<a|1<<b)
                if guard(A,R): self.cutguard(A,(a,b),R); win=True
            if win: self.Z["guard_win"]+=1; continue
            hist=[len(paths(A,k)) for k in range(2,7)]
            if hist[-2]:
                T=trap(A,3,F); self.Z["trap"]+=1
                if all(T):
                    print("COUNTEREXAMPLE",A,"path counts",hist,"T",T,flush=True)
                    return "FOUND"
            else: self.Z["no_P5"]+=1
            self.add(*(-x if x in m else x for x in self.free))
        return "PARTIAL"

end=time.monotonic()+272
for n,h in [(16,4),(16,5),(17,4),(17,5),(17,6),(18,4),(18,5),(18,6),(19,4),(19,5),(19,6)]:
    if time.monotonic()>end-9: break
    t=time.monotonic(); g=Search(n,h)
    status=g.run(min(end,time.monotonic()+({16:65,17:48}.get(n,35))))
    print(n,h,status,dict(g.Z),"sec",round(time.monotonic()-t,2),flush=True)
    g.s.delete()
    if status=="FOUND": break
```
