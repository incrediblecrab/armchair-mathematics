```python
from itertools import combinations as C, combinations_with_replacement as CW
from collections import Counter
import time, numpy as np
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

def bits(m):
    while m:
        b=m&-m
        yield b.bit_length()-1
        m-=b

def components(A,S):
    while S:
        R=front=S&-S
        while front:
            u=0
            for v in bits(front): u|=A[v]
            front=u&S&~R; R|=front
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
    n=len(A); F=(1<<n)-1; N=[z|1<<i for i,z in enumerate(A)]
    I=[list(bits(m)) for m in N]
    T=np.full((n,)*t,F,dtype=np.uint32)
    for i in range(t):
        sh=[1]*t; sh[i]=n
        T&=np.array([F^m for m in N],dtype=np.uint32).reshape(sh)
    while True:
        D=np.zeros_like(T)
        for v in range(n): D|=((T>>v)&1)*np.uint32(N[v])
        for i in range(t):
            X=np.moveaxis(D,i,0)
            D=np.moveaxis(np.stack([np.bitwise_and.reduce(X[J],axis=0) for J in I]),0,i)
        U=T&D
        if np.array_equal(T,U): return [int(T[p]) for p in CW(range(n),t)]
        T=U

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
        k=tuple(sorted(s))
        if k not in self.cache:
            v=self.cache[k]=self.var()
            for x in s: self.add(-v,x)
            self.add(v,*(-x for x in s))
        return self.cache[k]
    def bound(self,X,k,least=True,g=1):
        X=list(X); k-=X.count(1); X=[i for i in X if abs(i)>1]
        if (least and k<=0) or (not least and k>=len(X)): return
        if (least and k>len(X)) or (not least and k<0): self.add(-g); return
        z=(CardEnc.atleast if least else CardEnc.atmost)(X,bound=k,top_id=self.top,encoding=EncType.seqcounter)
        self.top=max(self.top,z.nv)
        for c in z.clauses: self.add(-g,*c)
    def lex(self,L,R):
        g=1
        for a,b in zip(L,R):
            if a==b: continue
            self.add(-g,-a,b)
            v=self.var(); self.add(-g,a,b,v); self.add(-g,-a,-b,v); g=v

    def __init__(self,n,h):
        self.n=n; self.Z=Counter(); self.top=1; self.cache={}
        self.s=Solver(name="cadical195"); self.s.add_clause([1])
        self.V=V=range(n); self.F=(1<<n)-1; B=5+h; self.free=[]
        E=self.E=[[-1]*n for _ in V]
        for i,j in C(V,2):
            if j<5: e=1 if j-i in (1,4) else -1
            elif 5<=i<j<B: e=1 if j-i in (1,h-1) else -1
            elif i in (0,2) and 5<=j<B: e=-1
            else: e=self.var(); self.free.append(e)
            E[i][j]=E[j][i]=e
        # Maximize the same full word under seed symmetries and extra
        # transpositions. This gives a connected ordering relative to the
        # union of the two cycles, including when those cycles are anticomplete.
        seq=[(i,5+j) for j in range(h) for i in (1,3,4)]+list(C(V,2))
        L=[-E[i][j] for i,j in seq]
        for t in range(h):
            for d in (-1,1):
                for flip in (0,1):
                    p=[(2-i)%5 if flip and i<5 else 5+(t+d*(i-5))%h if 5<=i<B else i for i in V]
                    self.lex(L,[-E[p[i]][p[j]] for i,j in seq])
        for x,y in C(range(B,n),2):
            I=[i for i in V if i not in (x,y)]
            self.lex([-E[x][i] for i in I],[-E[y][i] for i in I])
        for x in range(B,n): self.add(*(E[i][x] for i in range(x)))
        for v in V: self.bound(E[v],n-14,False)
        for i in V:
            for j in V:
                if i!=j: self.add(*(self.both(E[i][w],-E[j][w]) for w in V if w not in (i,j)))
        self.G=G={}
        for i,j in C(V,2):
            W=G[i,j]=[self.both(-E[i][w],-E[j][w]) if w not in (i,j) else -1 for w in V]
            self.bound(W,4)
        for i,j,k in C(V,3):
            self.add(*(self.both(G[i,j][w],-E[k][w]) for w in V if w not in (i,j,k)))
        # Partition by the maximum exterior hole length among the five
        # anchor guard pairs. Previously exhausted larger-h cases justify
        # requiring all five witnesses to have order <=h in this branch.
        for j in range(1,5):
            p=tuple(sorted((j,(j+2)%5))); W=G[p]
            I=[i for i in range(5,n) if W[i]!=-1]; q={i:self.var() for i in I}
            self.bound(q.values(),4); self.bound(q.values(),h,False)
            for i in I:
                self.add(-q[i],W[i])
                adj=[self.both(q[x],E[i][x]) for x in I if x!=i]
                self.bound(adj,2,True,q[i]); self.bound(adj,2,False,q[i])
            for i,x,y in C(I,3):
                self.add(-q[i],-q[x],-q[y],-E[i][x],-E[i][y],-E[x][y])
        # Every two seed vertices have intersecting closed radius-two balls:
        # a shortest path of length >=5 would contain an induced P6.
        ball={}
        for i in range(B):
            for j in V:
                if i==j: z=1
                else:
                    p=tuple(sorted((i,j)))
                    if p in ball: continue
                    via=[self.both(E[i][w],E[w][j]) for w in V if w not in (i,j)]
                    z=-self.both(-E[i][j],*(-x for x in via))
                ball[tuple(sorted((i,j)))]=z
        for i,j in C(range(B),2):
            self.add(*(self.both(ball[tuple(sorted((i,w)))],ball[tuple(sorted((j,w)))]) for w in V))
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
                    if len(new)<=(14,10,9)[u]: visit(p+(y,),new,u)
        visit((),[],0); self.s.append_formula(cuts); self.Z["pre_paths"]=len(cuts)

    def cutguard(self,A,p,R):
        S=R; needed=set(); E=self.E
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
        V=self.V; E=self.E; F=self.F
        while time.monotonic()<end:
            if not self.s.solve(): return "EXHAUSTED"
            m={i for i in self.s.get_model() if i>0}
            A=[sum(1<<j for j in V if E[i][j] in m) for i in V]
            self.Z["models"]+=1
            assert next(components(A,F))==F
            cut=False
            for v in V:
                R=F&~(A[v]|1<<v); cc=list(components(A,R))
                if any(S.bit_count()>=13 for S in cc): continue
                cl=[-E[v][i] for i in bits(A[v])]
                for k,S in enumerate(cc):
                    for U in cc[:k]: cl.extend(E[i][j] for i in bits(S) for j in bits(U))
                self.add(*cl); cut=True
            if cut: self.Z["small"]+=1
            ps=paths(A,6,80)
            if ps:
                for q in ps:
                    self.add(*(-E[x][y] if j==i+1 else E[x][y] for i,x in enumerate(q)
                               for j,y in enumerate(q) if i<j))
                self.Z["P6_models"]+=1; self.Z["lazy_P6"]+=len(ps); continue
            if cut: continue
            for a,b in self.G:
                R=F&~(A[a]|A[b]|1<<a|1<<b)
                if guard(A,R): self.cutguard(A,(a,b),R); cut=True
            if cut: self.Z["guard_win"]+=1; continue
            hist=[len(paths(A,k)) for k in range(2,7)]
            if hist[-2]:
                T=trap(A,3); self.Z["trap_tests"]+=1
                if all(T):
                    print("COUNTEREXAMPLE",A,"P2..P6",hist,"T",T,flush=True)
                    return "FOUND"
            self.add(*(-e if e in m else e for e in self.free))
        return "PARTIAL"

end=time.monotonic()+272
for n,h in [(20,4),(21,6),(21,5),(21,4)]:
    if time.monotonic()>end-7: break
    t=time.monotonic(); g=Search(n,h)
    status=g.run(min(end,time.monotonic()+(205 if n==20 else 115)))
    print(n,h,status,dict(g.Z),"sec",round(time.monotonic()-t,2),flush=True)
    g.s.delete()
    if status!="EXHAUSTED": break
```
