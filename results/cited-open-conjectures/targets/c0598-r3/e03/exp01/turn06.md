```python
from itertools import combinations as C, combinations_with_replacement as CW, product
from functools import lru_cache
from collections import Counter
import time
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

# Local test within the same two-guard search. Guard v is parked, R is a
# component outside N[v], and x meets R and is adjacent to v. Within S=R+x,
# every induced P5 starting at x is forbidden (prepend v). If two roaming cops
# win with the robber confined to R, this R cannot defeat the parked guard.
def bits(m):
    while m:
        b=m&-m
        yield b.bit_length()-1
        m-=b

def comp(A,S):
    B=F=S&-S
    while F:
        z=0
        for i in bits(F): z|=A[i]
        F=z&S&~B; B|=F
    return B

def paths(A,k,root=None,lim=0):
    out=[]
    def visit(p,W):
        v=p[-1]
        if len(p)==k:
            if root is not None or p[0]<v: out.append(p)
            return
        for w in bits(A[v]&W):
            visit(p+(w,),W&~A[v]&~(1<<w))
            if lim and len(out)>=lim: break
    for v in range(len(A)) if root is None else [root]:
        visit((v,),((1<<len(A))-1)^(1<<v))
        if lim and len(out)>=lim: break
    return out

def guard(A,R):
    while R:
        U=comp(A,R); R^=U
        while U&(U-1):
            for i in bits(U):
                N=(A[i]|1<<i)&U
                if any(N&~(A[j]|1<<j)==0 for j in bits(N^(1<<i))):
                    U^=1<<i; break
            else: return False
    return True

def trap(A,t,F):
    N=[m|1<<i for i,m in enumerate(A)]
    P=list(CW(range(len(A)),t)); idx={p:i for i,p in enumerate(P)}
    M=[{idx[tuple(sorted(q))] for q in product(*(bits(N[i]) for i in p))} for p in P]
    T=[]
    for p in P:
        m=F
        for i in p: m&=~N[i]
        T.append(m)
    while True:
        @lru_cache(None)
        def reply(m):
            s=0
            for i in bits(m): s|=N[i]
            return s
        D=list(map(reply,T)); U=T[:]
        for i,js in enumerate(M):
            for j in js:
                U[i]&=D[j]
                if not U[i]: break
        if U==T: return T
        T=U

class Local:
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
    def lex(self,L,R):
        g=1
        for a,b in zip(L,R):
            if a==b: continue
            self.add(-g,-a,b)
            v=self.var(); self.add(-g,a,b,v); self.add(-g,-a,-b,v); g=v

    def __init__(self,m,h):
        self.m=m; self.h=h; self.top=1; self.Z=Counter()
        self.s=Solver(name="cadical195"); self.s.add_clause([1])
        V=self.V=range(m+1); self.F=(1<<(m+1))-2
        E=self.E=[[-1]*(m+1) for i in V]; self.free=[]
        for i,j in C(V,2):
            if i==0 and j<=h: e=-1
            elif 1<=i<j<=h: e=1 if j-i in (1,h-1) else -1
            else: e=self.var(); self.free.append(e)
            E[i][j]=E[j][i]=e
        L=[E[i][j] for i,j in C(V,2)]
        for t in range(h):
            for d in (-1,1):
                perm=[1+(t+d*(i-1))%h if 1<=i<=h else i for i in V]
                self.lex(L,[E[perm[i]][perm[j]] for i,j in C(V,2)])
        for i in range(h+1,m):
            W=[z for z in V if z not in (i,i+1)]
            self.lex([E[i][z] for z in W],[E[i+1][z] for z in W])
        self.add(E[0][m])
        # Each pair of roaming cops must admit a safe start in R.
        for i,j in C(V,2):
            self.add(*(self.both(-E[i][w],-E[j][w]) for w in range(1,m+1) if w not in (i,j)))
        for i in V:
            W=[-E[i][j] for j in range(1,m+1) if i!=j]
            k=4-W.count(1); X=[w for w in W if abs(w)>1]
            if k>len(X): self.add()
            elif k>0:
                z=CardEnc.atleast(X,bound=k,top_id=self.top,encoding=EncType.seqcounter)
                self.top=max(self.top,z.nv); self.s.append_formula(z.clauses)
        # Least resistant |R| only: an open- or closed-neighborhood fold
        # inside R preserves connectivity, attachment to x and two-cop wins.
        for i in range(1,m+1):
            for j in range(1,m+1):
                if i!=j: self.add(*(self.both(E[i][w],-E[j][w]) for w in V if w not in (i,j)))
        cuts=set()
        def visit(p,L,t,root):
            if len(p)==(5 if root else 6):
                if root or p[0]<p[-1]: cuts.add(tuple(sorted(L)))
                return
            for y in V:
                u=t+(y>h)
                if u>3 or y in p: continue
                new=L[:]
                for i,x in enumerate(p):
                    d=-E[x][y] if i==len(p)-1 else E[x][y]
                    if d==1: break
                    if d!=-1: new.append(d)
                else:
                    if len(new)<=(13 if root else 10): visit(p+(y,),new,u,root)
        visit((0,),[],0,True); visit((),[],0,False)
        self.s.append_formula(cuts); self.Z["pre_paths"]=len(cuts)

    def cutguard(self,A,a,R):
        S=R; needed=set(); E=self.E
        while S:
            for v in bits(S):
                N=A[v]&S
                if all(N&~(A[x]|1<<x)==0 for x in bits(N)): break
            else:
                self.add(*(E[a][i] if R&(1<<i) else -E[a][i] for i in range(1,self.m+1) if i!=a),
                         *(-E[i][j] if A[i]&(1<<j) else E[i][j] for i,j in C(bits(R),2)))
                return
            S^=1<<v
            for x in bits(S&~N): needed.add(E[v][x])
            for x,y in C(bits(N),2): needed.add(-E[x][y])
        self.add(*(-E[a][i] for i in range(1,self.m+1) if i!=a and not R&(1<<i)),*needed)

    def run(self,end):
        E=self.E; V=self.V; F=self.F
        while time.monotonic()<end:
            if not self.s.solve(): return "EXHAUSTED"
            m={i for i in self.s.get_model() if i>0}
            A=[sum(1<<j for j in V if E[i][j] in m) for i in V]
            self.Z["models"]+=1
            S=comp(A,F)
            if S!=F:
                self.add(*(E[i][j] for i in bits(S) for j in bits(F^S)))
                self.Z["disconnected_R"]+=1; continue
            ps=paths(A,5,0,60)+paths(A,6,lim=60)
            if ps:
                for q in ps:
                    self.add(*(-E[x][y] if j==i+1 else E[x][y] for i,x in enumerate(q)
                               for j,y in enumerate(q) if i<j))
                self.Z["path_models"]+=1; continue
            # R is a single component here, so one of the roamers can
            # also park anywhere in S after v has confined the robber.
            win=False
            for a in V:
                R=F&~(A[a]|1<<a)
                if guard(A,R): self.cutguard(A,a,R); win=True
            if win: self.Z["guard_win"]+=1; continue
            T=trap(A,2,F); self.Z["two_cop_tables"]+=1
            if all(T):
                print("LOCAL LIMIT (not a counterexample)",A,"root",0,"P5 at root",
                      len(paths(A,5,0)),"P6",len(paths(A,6)),"trap",T,flush=True)
                return "RESISTANT"
            self.add(*(-e if e in m else e for e in self.free))
        return "PARTIAL"

end=time.monotonic()+272
for m in range(9,16):
    statuses=[]
    for h in (4,5,6):
        t=time.monotonic()
        if t>end-5: break
        g=Local(m,h); status=g.run(min(end,time.monotonic()+min(65,12*max(1,m-9))))
        print("|R|",m,"H",h,status,dict(g.Z),"seconds",round(time.monotonic()-t,2),flush=True)
        g.s.delete(); statuses.append(status)
        if status=="RESISTANT": break
    if len(statuses)!=3 or any(s!="EXHAUSTED" for s in statuses): break
```
