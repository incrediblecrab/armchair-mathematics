```python
from itertools import combinations as C, combinations_with_replacement as CW, product
from functools import lru_cache
from collections import Counter
import time
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

def bits(m):
    while m:
        b=m&-m
        yield b.bit_length()-1
        m-=b

def components(A,S):
    while S:
        R=F=S&-S
        while F:
            u=0
            for i in bits(F): u|=A[i]
            F=u&S&~R; R|=F
        yield R
        S^=R

def paths(A,k,lim=0):
    out=[]
    def visit(q,W):
        v=q[-1]
        if len(q)==k:
            if q[0]<v: out.append(q)
            return
        for w in bits(W&A[v]):
            visit(q+(w,),W&~A[v]&~(1<<w))
            if lim and len(out)>=lim: break
    for v in range(len(A)):
        visit((v,),((1<<len(A))-1)^(1<<v))
        if lim and len(out)>=lim: break
    return out

def guard(A,R):
    for S in components(A,R):
        while S&(S-1):
            for i in bits(S):
                N=(A[i]|1<<i)&S
                if any(not N&~(A[j]|1<<j) for j in bits(N^(1<<i))):
                    S^=1<<i; break
            else: return False
    return True

def trap(A,t):
    n=len(A); N=[e|1<<i for i,e in enumerate(A)]
    P=list(CW(range(n),t)); idx={q:i for i,q in enumerate(P)}
    M=[{idx[tuple(sorted(q))] for q in product(*(bits(N[i]) for i in p))} for p in P]
    T=[]
    for p in P:
        W=(1<<n)-1
        for i in p: W&=~N[i]
        T.append(W)
    rounds=0
    while True:
        @lru_cache(None)
        def reply(W):
            s=0
            for i in bits(W): s|=N[i]
            return s
        D=list(map(reply,T)); U=T[:]
        for i,js in enumerate(M):
            for j in js:
                U[i]&=D[j]
                if not U[i]: break
        if U==T: return T,rounds
        T=U; rounds+=1

class Search:
    def var(self): self.top+=1; return self.top
    def add(self,*l):
        s=set(l)
        if 1 in s or any(-i in s for i in s): return
        s.discard(-1); self.s.add_clause(list(s))
    def both(self,*l):
        s=set(l); s.discard(1)
        if -1 in s or any(-i in s for i in s): return -1
        if not s: return 1
        if len(s)==1: return s.pop()
        v=self.var()
        for x in s: self.add(-v,x)
        self.add(v,*(-x for x in s)); return v
    def bound(self,X,k,least=True,g=1):
        X=list(X); k-=X.count(1); X=[i for i in X if abs(i)>1]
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
        self.top=1; self.Z=Counter(); self.s=Solver(name="cadical195"); self.s.add_clause([1])
        self.n=n; self.h=h; self.V=V=range(n); self.base=B=5+h; self.F=(1<<n)-1
        E=self.E=[[-1]*n for _ in V]; self.free=[]
        for i,j in C(V,2):
            if j<5: e=1 if j-i in (1,4) else -1
            elif 5<=i<j<B: e=1 if j-i in (1,h-1) else -1
            elif i in (0,2) and 5<=j<B: e=-1
            else: e=self.var(); self.free.append(e)
            E[i][j]=E[j][i]=e
        L=[E[i][5+j] for j in range(h) for i in (1,3,4)]
        for t in range(h):
            for d in (-1,1):
                for I in [(1,3,4),(1,4,3)]:
                    self.lex(L,[E[i][5+(t+d*j)%h] for j in range(h) for i in I])
        for x in range(B,n-1):
            I=[i for i in V if i not in (x,x+1)]
            self.lex([E[x][i] for i in I],[E[x+1][i] for i in I])
        for i in V: self.bound(E[i],n-13,False)
        # Least-order target only. If i folds onto j, play on G-i against the
        # robber's projection i->j. At a shadow capture with robber on i,
        # the cop on j guards every exit from i while another cop approaches.
        for i in V:
            for j in V:
                if i!=j:
                    self.add(*(self.both(E[i][w],-E[j][w]) for w in V if w not in (i,j)))
        G=self.G={}
        for i,j in C(V,2):
            W=G[i,j]=[self.both(-E[i][w],-E[j][w]) if w not in (i,j) else -1 for w in V]
            self.bound(W,4)
        for i,j,k in C(V,3):
            self.add(*(self.both(G[i,j][w],-E[k][w]) for w in V if w not in (i,j,k)))
        for j in range(1,5):
            p=tuple(sorted((j,(j+2)%5))); W=G[p]
            I=[i for i in range(5,n) if W[i]!=-1]; q={i:self.var() for i in I}
            self.bound(q.values(),4); self.bound(q.values(),6,False)
            for i in I:
                self.add(-q[i],W[i])
                adj=[self.both(q[x],E[i][x]) for x in I if x!=i]
                self.bound(adj,2,True,q[i]); self.bound(adj,2,False,q[i])
            for i,x,y in C(I,3):
                self.add(-q[i],-q[x],-q[y],-E[i][x],-E[i][y],-E[x][y])
        cuts=set()
        def visit(p,L,t):
            if len(p)==6:
                if p[0]<p[-1]: cuts.add(tuple(sorted(L)))
                return
            for y in V:
                u=t+(y>=B)
                if u>2 or y in p: continue
                new=L[:]
                for i,x in enumerate(p):
                    d=-E[x][y] if i==len(p)-1 else E[x][y]
                    if d==1: break
                    if d!=-1: new.append(d)
                else:
                    if len(new)<=(14,10,8)[u]: visit(p+(y,),new,u)
        visit((),[],0); self.s.append_formula(cuts); self.Z["pre_P6"]=len(cuts)

    def cutguard(self,A,p,R):
        E=self.E; S=R; needed=set()
        while S:
            for v in bits(S):
                N=A[v]&S
                if all(not N&~(A[x]|1<<x) for x in bits(N)): break
            else:
                self.add(*(self.G[p][i] if not R&(1<<i) else -self.G[p][i] for i in self.V),
                         *(-E[i][j] if A[i]&(1<<j) else E[i][j] for i,j in C(bits(R),2)))
                return
            S^=1<<v
            for x in bits(S&~N): needed.add(E[v][x])
            for x,y in C(bits(N),2): needed.add(-E[x][y])
        self.add(*(self.G[p][i] for i in self.V if not R&(1<<i)),*needed)

    def run(self,end):
        E=self.E; V=self.V; F=self.F; first=True
        while time.monotonic()<end:
            if not self.s.solve(): return "EXHAUSTED"
            m={i for i in self.s.get_model() if i>0}
            A=[sum(1<<j for j in V if E[i][j] in m) for i in V]
            self.Z["models"]+=1
            S=next(components(A,F))
            if S!=F:
                self.add(*(E[i][j] for i in bits(S) for j in bits(F^S)))
                self.Z["disconnected"]+=1; continue
            # At least one component outside each N[v] must have >=12
            # vertices. If not, certify the partition without freezing any
            # internal edges or requiring the residual not to shrink.
            small=False
            for v in V:
                R=F&~(A[v]|1<<v); cc=list(components(A,R))
                if any(S.bit_count()>=12 for S in cc): continue
                cut=[-E[v][x] for x in bits(A[v])]
                for i,S in enumerate(cc):
                    for U in cc[:i]:
                        cut.extend(E[x][y] for x in bits(S) for y in bits(U))
                self.add(*cut); small=True
            if small: self.Z["small_components"]+=1; continue
            ps=paths(A,6,64)
            if ps:
                for q in ps:
                    self.add(*(-E[x][y] if j==i+1 else E[x][y] for i,x in enumerate(q)
                               for j,y in enumerate(q) if i<j))
                self.Z["P6_models"]+=1; self.Z["lazy_P6"]+=len(ps); continue
            win=False
            for a,b in self.G:
                R=F&~(A[a]|A[b]|1<<a|1<<b)
                if guard(A,R): self.cutguard(A,(a,b),R); win=True
            if win: self.Z["guard_win"]+=1; continue
            hist=[len(paths(A,k)) for k in range(2,7)]
            if hist[-2]:
                T,t=trap(A,3); self.Z["trap_tests"]+=1
                if all(T):
                    print("COUNTEREXAMPLE",A,"P2..P6",hist,"T",T,flush=True)
                    return "FOUND"
                if first:
                    U,s=trap(A,2)
                    print("guard-filter survivor",A,"P2..P6",hist,
                          "two-cop: masks/covered/states/rounds",len(U),sum(map(bool,U)),sum(z.bit_count() for z in U),s,
                          "three-cop:",len(T),sum(map(bool,T)),sum(z.bit_count() for z in T),t,flush=True)
                    first=False
            else: self.Z["no_P5"]+=1
            self.add(*(-e if e in m else e for e in self.free))
        return "PARTIAL"

end=time.monotonic()+274
for n,h in [(18,4),(18,5),(18,6),(19,6),(19,5),(19,4),(20,6),(20,5),(20,4)]:
    if time.monotonic()>end-6: break
    t=time.monotonic(); g=Search(n,h)
    status=g.run(min(end,time.monotonic()+({18:85,19:58,20:30}[n])))
    print(n,h,status,dict(g.Z),"sec",round(time.monotonic()-t,2),flush=True)
    g.s.delete()
    if status=="FOUND": break
```
