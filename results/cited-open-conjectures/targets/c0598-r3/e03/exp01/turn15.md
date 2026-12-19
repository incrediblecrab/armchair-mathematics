```python
from itertools import combinations as C
from collections import Counter
from functools import lru_cache
import time, numpy as np
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

# Order 20, maximum degree 6: choose a degree-six guard v and, among
# its six neighbors, a connector x with smallest trace t on R=G-N[v].
# All 13 vertices of R are in the same component in a minimal target.
# Degree capacity gives 2|E(R)| + 6t <= 78. The folded-R case was
# already excluded by the two kernel extension searches in turn 13.
def bits(m):
    while m:
        b=m&-m
        yield b.bit_length()-1
        m-=b

def comp(A,S):
    seen=fr=S&-S
    while fr:
        z=0
        for i in bits(fr): z|=A[i]
        fr=z&S&~seen; seen|=fr
    return seen

def paths(A,k,root=None,lim=0):
    out=[]
    def visit(q,W):
        v=q[-1]
        if len(q)==k:
            if root is not None or q[0]<v: out.append(q)
            return
        for w in bits(A[v]&W):
            visit(q+(w,),W&~A[v]&~(1<<w))
            if lim and len(out)>=lim: break
    for v in range(len(A)) if root is None else [root]:
        visit((v,),((1<<len(A))-1)^(1<<v))
        if lim and len(out)>=lim: break
    return out

def guard(A,R):
    while R:
        U=comp(A,R); R^=U
        while U&(U-1):
            for x in bits(U):
                N=(A[x]|1<<x)&U
                if any(not N&~(A[y]|1<<y) for y in bits(N^(1<<x))):
                    U^=1<<x; break
            else: return False
    return True

def trap(A,F,t=2):
    n=len(A); N=[z|1<<i for i,z in enumerate(A)]
    I=[list(bits(m)) for m in N]
    T=np.full((n,)*t,F,dtype=np.uint32)
    for i in range(t):
        sh=[1]*t; sh[i]=n
        T&=np.array([F&~m for m in N],dtype=np.uint32).reshape(sh)
    while True:
        D=np.zeros_like(T)
        for v in bits(F): D|=((T>>v)&1)*np.uint32(N[v]&F)
        for i in range(t):
            X=np.moveaxis(D,i,0)
            D=np.moveaxis(np.stack([np.bitwise_and.reduce(X[J],axis=0) for J in I]),0,i)
        U=T&D
        if np.array_equal(T,U): return T
        T=U

def extend(A,m):
    b=1<<len(A)
    return tuple(z|(b if m>>i&1 else 0) for i,z in enumerate(A))+(m,)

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
    def bound(self,X,k,least=True):
        X=list(X); k-=X.count(1); X=[i for i in X if abs(i)>1]
        if (least and k<=0) or (not least and k>=len(X)): return
        if (least and k>len(X)) or (not least and k<0): self.add(); return
        z=(CardEnc.atleast if least else CardEnc.atmost)(X,bound=k,top_id=self.top,encoding=EncType.seqcounter)
        self.top=max(self.top,z.nv); self.s.append_formula(z.clauses)
    def lex(self,L,R):
        g=1
        for a,b in zip(L,R):
            if a==b: continue
            self.add(-g,-a,b)
            v=self.var(); self.add(-g,a,b,v); self.add(-g,-a,-b,v); g=v

    def __init__(self,h,t):
        self.t=t; self.top=1; self.Z=Counter()
        self.s=Solver(name="cadical195"); self.s.add_clause([1])
        V=range(14); self.free=[]; E=self.E=[[-1]*14 for _ in V]
        for i,j in C(V,2):
            if i==0: e=1 if j>=14-t else -1
            elif j<=h: e=1 if j-i in (1,h-1) else -1
            else: e=self.var(); self.free.append(e)
            E[i][j]=E[j][i]=e
        L=[E[i][j] for i,j in C(V,2)]
        for a in range(h):
            for d in (-1,1):
                p=[1+(a+d*(i-1))%h if 1<=i<=h else i for i in V]
                self.lex(L,[E[p[i]][p[j]] for i,j in C(V,2)])
        for a,b in C(range(1+h,14),2):
            if E[0][a]==E[0][b]:
                W=[i for i in V if i not in (a,b)]
                self.lex([E[a][i] for i in W],[E[b][i] for i in W])
        self.bound((E[i][j] for i,j in C(range(1,14),2)),39-3*t,False)
        for i in range(1,14):
            self.bound(E[i],6,False)
            for j in range(1,14):
                if i!=j: self.add(*(self.both(E[i][w],-E[j][w]) for w in range(1,14) if w not in (i,j)))
        for a,b in C(V,2):
            self.add(*(self.both(-E[a][i],-E[b][i]) for i in range(1,14) if i not in (a,b)))
        cuts=set()
        def visit(p,L,t,root):
            if len(p)==(5 if root else 6):
                if root or p[0]<p[-1]: cuts.add(tuple(sorted(L)))
                return
            for y in V:
                u=t+(y>h)
                if u>4 or y in p: continue
                new=L[:]
                for i,x in enumerate(p):
                    z=-E[x][y] if i==len(p)-1 else E[x][y]
                    if z==1: break
                    if z!=-1: new.append(z)
                else:
                    if len(new)<=(9 if root else 7): visit(p+(y,),new,u,root)
        visit((0,),[],0,True); visit((),[],0,False)
        self.s.append_formula(cuts)

    def cutguard(self,A,a,R):
        E=self.E; S=R; needed=set()
        while S:
            for v in bits(S):
                N=A[v]&S
                if all(not N&~(A[x]|1<<x) for x in bits(N)): break
            else:
                self.add(*(E[a][i] if R&(1<<i) else -E[a][i] for i in range(1,14) if i!=a),
                         *(-E[i][j] if A[i]&(1<<j) else E[i][j] for i,j in C(bits(R),2)))
                return
            S^=1<<v
            for x in bits(S&~N): needed.add(E[v][x])
            for x,y in C(bits(N),2): needed.add(-E[x][y])
        self.add(*(-E[a][i] for i in range(1,14) if i!=a and not R&(1<<i)),*needed)

    def pack(self,A):
        K=tuple(z>>1 for z in A[1:]); x=A[0]>>1; F=8191
        cap=[6-z.bit_count() for z in K]
        traces=[x]
        for s in range(1,8192):
            if s==x or not self.t<=s.bit_count()<=5 or any(cap[i]<(1+((x>>i)&1)) for i in bits(s)): continue
            B=extend(K,s)
            if paths(B,5,13,1) or paths(B,6,lim=1): continue
            if any(guard(B,F&~(z|1<<i)) for i,z in enumerate(B)): continue
            if np.all(trap(B,F)): traces.append(s)
        @lru_cache(None)
        def pair(s,t):
            for e in (0,1):
                B=extend(extend(K,s),t|(e<<13))
                if not paths(extend(B,3<<13),6,lim=1) and np.all(trap(B,F)): return True
            return False
        for i in bits(x): cap[i]-=1
        def rec(start,chosen):
            if len(chosen)==6: return chosen
            for j in range(start,len(traces)):
                s=traces[j]
                if all(cap[i]>0 for i in bits(s)) and all(pair(y,s) for y in chosen):
                    for i in bits(s): cap[i]-=1
                    ans=rec(j,chosen+(s,))
                    for i in bits(s): cap[i]+=1
                    if ans: return ans
        return rec(0,(x,))

    def run(self,end):
        E=self.E; V=range(14); F=16382
        while time.monotonic()<end:
            self.s.conf_budget(3000); ans=self.s.solve_limited()
            if ans is None: continue
            if not ans: return "EXHAUSTED"
            m={i for i in self.s.get_model() if i>0}
            A=[sum(1<<j for j in V if E[i][j] in m) for i in V]; self.Z["models"]+=1
            U=comp(A,F)
            if U!=F:
                self.add(*(E[i][j] for i in bits(U) for j in bits(F^U))); continue
            ps=paths(A,5,0,50)+paths(A,6,lim=50)
            if ps:
                for q in ps:
                    self.add(*(-E[x][y] if j==i+1 else E[x][y] for i,x in enumerate(q)
                               for j,y in enumerate(q) if i<j))
                continue
            win=False
            for a in V:
                R=F&~(A[a]|1<<a)
                if guard(A,R): self.cutguard(A,a,R); win=True
            if win: continue
            self.Z["tables"]+=1
            if np.all(trap(A,F)):
                self.Z["resistant"]+=1
                P=self.pack(A)
                if P:
                    print("LOCAL PACK (not a counterexample)",A,P,flush=True)
                    return "PACK"
            self.add(*(-e if e in m else e for e in self.free))
        return "PARTIAL"

end=time.monotonic()+274
# t=1 is impossible: x's unique neighbor r starts no induced P4 in R,
# or prepending x gives a rooted P5. Park one cop at r; a neighbor of r
# touching a residual component must dominate it, by the same P4 exclusion.
for t in (5,4,3,2):
    for h in (6,5,4):
        if time.monotonic()>end-4: break
        a=time.monotonic(); g=Local(h,t)
        s=g.run(min(end,time.monotonic()+{5:16,4:18,3:24,2:40}[t]))
        print("degree 6, |R|=13, min trace",t,"H",h,s,dict(g.Z),
              "sec",round(time.monotonic()-a,2),flush=True)
        g.s.delete()
```
