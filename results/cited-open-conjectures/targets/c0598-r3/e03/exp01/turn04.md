```python
from itertools import combinations as cb, combinations_with_replacement as cwr, product
from collections import Counter
from functools import lru_cache
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType
import time

def bits(m):
    while m:
        b=m&-m
        yield b.bit_length()-1
        m-=b

def component(A,S):
    B=F=S&-S
    while F:
        z=0
        for i in bits(F): z|=A[i]
        F=z&S&~B
        B|=F
    return B

def paths(A,k,limit=0):
    out=[]
    def extend(p,W):
        v=p[-1]
        if len(p)==k:
            if p[0]<v: out.append(p)
            return
        for w in bits(A[v]&W):
            extend(p+(w,),W&~A[v]&~(1<<w))
            if limit and len(out)>=limit: break
    for v in range(len(A)):
        extend((v,),((1<<len(A))-1)^(1<<v))
        if limit and len(out)>=limit: break
    return out

def losing_residual(A,R):
    while R:
        U=component(A,R); R^=U
        while U&(U-1):
            for x in bits(U):
                N=(A[x]|1<<x)&U
                if any(N&~(A[y]|1<<y)==0 for y in bits(N^(1<<x))):
                    U^=1<<x
                    break
            else: return False
    return True

def trap(A):
    V=range(len(A)); F=(1<<len(A))-1
    N=[m|1<<v for v,m in enumerate(A)]
    P=list(cwr(V,3)); I={q:i for i,q in enumerate(P)}
    M=[{I[tuple(sorted(t))] for t in product(*(bits(N[v]) for v in q))} for q in P]
    T=[F&~(N[a]|N[b]|N[c]) for a,b,c in P]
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

class Search:
    def var(self):
        self.top+=1
        return self.top
    def add(self,*l):
        s=set(l)
        if 1 in s or any(-i in s for i in s): return
        s.discard(-1)
        self.s.add_clause(list(s))
    def AND(self,l):
        s=set(l); s.discard(1)
        if -1 in s or any(-i in s for i in s): return -1
        if not s: return 1
        if len(s)==1: return s.pop()
        v=self.var()
        for x in s: self.add(-v,x)
        self.add(v,*(-x for x in s))
        return v
    def bound(self,X,k,least,when=1):
        X=list(X); k-=X.count(1); X=[x for x in X if abs(x)>1]
        if (least and k<=0) or (not least and k>=len(X)): return
        if (least and k>len(X)) or (not least and k<0):
            self.add(-when); return
        fn=CardEnc.atleast if least else CardEnc.atmost
        enc=fn(X,bound=k,top_id=self.top,encoding=EncType.seqcounter)
        self.top=max(self.top,enc.nv)
        for c in enc.clauses: self.add(-when,*c)
    def lex(self,L,R):
        same=1
        for a,b in zip(L,R):
            if a==b: continue
            self.add(-same,-a,b)
            nxt=self.var()
            self.add(-same,a,b,nxt); self.add(-same,-a,-b,nxt)
            same=nxt
    def __init__(self,n,h):
        self.n=n; self.h=h; self.top=1
        self.s=Solver(name="cadical195"); self.s.add_clause([1]); self.cnt=Counter()
        self.V=V=range(n); self.F=(1<<n)-1; base=5+h; self.free=[]
        self.E=E=[[-1]*n for _ in V]
        for i,j in cb(V,2):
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
        self.G={}
        for a,b in cb(V,2):
            W=self.G[a,b]=[self.AND((-E[a][i],-E[b][i])) if i not in (a,b) else -1 for i in V]
            self.bound(W,4,True)
        for a,b,c in cb(V,3):
            self.add(*(self.AND((self.G[a,b][i],-E[c][i])) for i in V if i not in (a,b,c)))
        for i in (1,2,3,4):
            a,b=sorted((i,(i+2)%5)); W=self.G[a,b]
            X=[v for v in range(5,n) if W[v]!=-1]
            Q={v:self.var() for v in X}
            self.bound(Q.values(),4,True); self.bound(Q.values(),6,False)
            for v in X:
                self.add(-Q[v],W[v])
                adj=[self.AND((Q[w],E[v][w])) for w in X if w!=v]
                self.bound(adj,2,True,Q[v]); self.bound(adj,2,False,Q[v])
            for u,v,w in cb(X,3):
                self.add(-Q[u],-Q[v],-Q[w],-E[u][v],-E[u][w],-E[v][w])
        cuts=set()
        def visit(q,L,extra):
            if len(q)==6:
                if q[0]<q[-1]: cuts.add(tuple(sorted(L)))
                return
            for y in V:
                t=extra+(y>=base)
                if t>2 or y in q: continue
                new=L[:]
                for j,x in enumerate(q):
                    d=-E[x][y] if j==len(q)-1 else E[x][y]
                    if d==1: break
                    if d!=-1: new.append(d)
                else:
                    if len(new)<=(12,8,5)[t]: visit(q+(y,),new,t)
        visit((),[],0)
        for cut in cuts: self.s.add_clause(list(cut))
        self.cnt["seed_and_short_P6_cuts"]=len(cuts)

    def guardcut(self,A,p,R):
        # If R is chordal, subsets inherit this certificate. Retain only
        # edge signs that certify a perfect elimination ordering.
        E=self.E; S=R; needed=set()
        while S:
            for v in bits(S):
                N=A[v]&S
                if all(N&~(A[x]|1<<x)==0 for x in bits(N)): break
            else:
                C=[self.G[p][i] if not R&(1<<i) else -self.G[p][i] for i in self.V]
                self.add(*C,*(-E[i][j] if A[i]&(1<<j) else E[i][j] for i,j in cb(bits(R),2)))
                return
            S^=1<<v
            for x in bits(S&~N): needed.add(E[v][x])
            for x,y in cb(bits(N),2): needed.add(-E[x][y])
        self.add(*(self.G[p][i] for i in self.V if not R&(1<<i)),*needed)

    def run(self,deadline):
        V=self.V; E=self.E; F=self.F
        while time.monotonic()<deadline:
            if not self.s.solve(): return "EXHAUSTED"
            pos=set(i for i in self.s.get_model() if i>0)
            A=[sum(1<<j for j in V if E[i][j] in pos) for i in V]
            self.cnt["models"]+=1
            S=component(A,F)
            if S!=F:
                self.add(*(E[i][j] for i in bits(S) for j in bits(F^S)))
                self.cnt["disconnected"]+=1; continue
            P=paths(A,6,40)
            if P:
                for q in P:
                    self.add(*(-E[x][y] if j==i+1 else E[x][y] for i,x in enumerate(q)
                               for j,y in enumerate(q) if i<j))
                self.cnt["P6_models"]+=1; self.cnt["lazy_path_cuts"]+=len(P); continue
            ps=paths(A,5,1)
            if not ps: self.cnt["no_P5"]+=1
            win=False
            for a,b in self.G:
                R=F&~(A[a]|A[b]|1<<a|1<<b)
                if losing_residual(A,R):
                    self.guardcut(A,(a,b),R); win=True
            if win: self.cnt["guard_wins"]+=1; continue
            if ps:
                hist=[len(paths(A,k)) for k in range(2,7)]
                T=trap(A); self.cnt["trap_tests"]+=1
                if all(T):
                    print("COUNTEREXAMPLE",A,"path counts",hist,"T",T,flush=True)
                    return "FOUND"
            self.add(*(-e if e in pos else e for e in self.free))
        return "PARTIAL"

end=time.monotonic()+272
for n in (14,15,16,17):
    for h in (4,5,6):
        if time.monotonic()>end-9: break
        t=time.monotonic()
        g=Search(n,h)
        status=g.run(min(end,time.monotonic()+{14:18,15:27,16:40,17:48}[n]))
        print(n,h,status,dict(g.cnt),"sec",round(time.monotonic()-t,2),flush=True)
        g.s.delete()
        if status=="FOUND": raise SystemExit
```
