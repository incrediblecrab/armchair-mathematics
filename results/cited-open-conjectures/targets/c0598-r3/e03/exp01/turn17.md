```python
from itertools import combinations as C
from collections import Counter, defaultdict
from functools import lru_cache
import time, numpy as np, networkx as nx
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

# Order 21. For maximum degree d=6,7 the outside of a maximum-degree
# guard has at most 14,13 vertices respectively. Catalogue irreducible
# R+x first. A fold in R+x reduces a resistant rooted graph to a smaller
# resistant rooted graph, so folded cases can be reconstructed separately.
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
        for w in bits(W&A[v]):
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
            for i in bits(U):
                N=(A[i]|1<<i)&U
                if any(not N&~(A[j]|1<<j) for j in bits(N^(1<<i))):
                    U^=1<<i; break
            else: return False
    return True

def trap(A,F):
    n=len(A); N=[z|1<<i for i,z in enumerate(A)]
    I=[list(bits(m)) for m in N]
    V=np.array([F&~m for m in N],dtype=np.uint32)
    T=V[:,None]&V[None,:]
    while True:
        D=np.zeros_like(T)
        for v in bits(F): D|=((T>>v)&1)*np.uint32(N[v]&F)
        for a in range(2):
            X=np.moveaxis(D,a,0)
            D=np.moveaxis(np.stack([np.bitwise_and.reduce(X[J],axis=0) for J in I]),0,a)
        U=T&D
        if np.array_equal(T,U): return T
        T=U

def remember(B):
    G=nx.Graph()
    G.add_nodes_from(range(len(B)))
    G.add_edges_from((i,j) for i,z in enumerate(B) for j in bits(z) if i<j)
    sig=tuple(sorted((d,nx.triangles(G,v)) for v,d in G.degree()))
    if not any(nx.is_isomorphic(G,H) for H in catalog[sig]):
        catalog[sig].append(G)
        print("new |R|",len(B),"unrooted adjacency masks",B,flush=True)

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
        k=tuple(sorted(s))
        if k not in self.cache:
            v=self.cache[k]=self.var()
            for x in s: self.add(-v,x)
            self.add(v,*(-x for x in s))
        return self.cache[k]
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

    def __init__(self,m,h,d,t,capacity):
        self.m=m; self.Z=Counter(); self.top=1; self.cache={}
        self.s=Solver(name="cadical195"); self.s.add_clause([1])
        V=self.V=range(m+1); self.F=(1<<(m+1))-2
        E=self.E=[[-1]*(m+1) for i in V]; self.free=[]
        for i,j in C(V,2):
            if i==0: e=1 if j>m-t else -1
            elif j<=h: e=1 if j-i in (1,h-1) else -1
            else: e=self.var(); self.free.append(e)
            E[i][j]=E[j][i]=e
        L=[E[i][j] for i,j in C(V,2)]
        for a in range(h):
            for delta in (-1,1):
                p=[1+(a+delta*(i-1))%h if 1<=i<=h else i for i in V]
                self.lex(L,[E[p[i]][p[j]] for i,j in C(V,2)])
        for a,b in C(range(1+h,m+1),2):
            if E[0][a]==E[0][b]:
                W=[i for i in V if i not in (a,b)]
                self.lex([E[a][i] for i in W],[E[b][i] for i in W])
        if capacity:
            self.bound((E[i][j] for i,j in C(range(1,m+1),2)),d*(m-t)//2,False)
        for i in range(1,m+1):
            self.bound(E[i],d,False)
            for j in range(1,m+1):
                if i!=j: self.add(*(self.both(E[i][w],-E[j][w]) for w in V if w not in (i,j)))
        for a,b in C(V,2):
            self.add(*(self.both(-E[a][i],-E[b][i]) for i in range(1,m+1) if i not in (a,b)))
        for a in V: self.bound((-E[a][i] for i in range(1,m+1) if i!=a),4)
        nbr=list(range(m-t+1,m+1))
        dist2=[1 if w==0 or w in nbr else -self.both(*(-E[y][w] for y in nbr)) for w in V]
        for i in range(1,m-t+1):
            self.add(dist2[i],*(self.both(E[i][w],dist2[w]) for w in range(1,m+1) if w!=i))
        cuts=set()
        def visit(p,L,extra,root):
            if len(p)==(5 if root else 6):
                if root or p[0]<p[-1]: cuts.add(tuple(sorted(L)))
                return
            for y in V:
                u=extra+(y>h)
                if (not root and u>3) or y in p: continue
                new=L[:]
                for i,x in enumerate(p):
                    z=-E[x][y] if i==len(p)-1 else E[x][y]
                    if z==1: break
                    if z!=-1: new.append(z)
                else:
                    if root or len(new)<=8: visit(p+(y,),new,u,root)
        visit((0,),[],0,True); visit((),[],0,False)
        self.s.append_formula(cuts)

    def cutguard(self,A,a,R):
        E=self.E; S=R; needed=set()
        while S:
            for v in bits(S):
                N=A[v]&S
                if all(not N&~(A[x]|1<<x) for x in bits(N)): break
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
            self.s.conf_budget(3000); ans=self.s.solve_limited()
            if ans is None: continue
            if not ans: return "EXHAUSTED"
            m={i for i in self.s.get_model() if i>0}
            A=[sum(1<<j for j in V if E[i][j] in m) for i in V]; self.Z["models"]+=1
            U=comp(A,F)
            if U!=F:
                self.add(*(E[i][j] for i in bits(U) for j in bits(F^U))); continue
            ps=paths(A,6,lim=60)
            if ps:
                for q in ps:
                    self.add(*(-E[x][y] if j==i+1 else E[x][y] for i,x in enumerate(q)
                               for j,y in enumerate(q) if i<j))
                continue
            assert not paths(A,5,0,1)
            win=False
            for a in V:
                R=F&~(A[a]|1<<a)
                if guard(A,R): self.cutguard(A,a,R); win=True
            if win: continue
            self.Z["tables"]+=1
            if np.all(trap(A,F)):
                self.Z["resistant"]+=1
                remember(tuple(z>>1 for z in A[1:]))
            self.add(*(-e if e in m else e for e in self.free))
        return "PARTIAL"

end=time.monotonic()+272
for m,d,cap in [(13,6,False),(13,7,True),(14,6,True)]:
    catalog=defaultdict(list); total=Counter()
    for t in range(2,d):
        rows=[]
        for h in (4,5,6):
            if time.monotonic()>end-4: break
            g=Local(m,h,d,t,cap)
            s=g.run(min(end,time.monotonic()+10)); total.update(g.Z)
            rows.append((h,s,dict(g.Z))); g.s.delete()
        print("m,d,edgeBudget,t",m,d,cap,t,rows,flush=True)
    print("summary",m,d,cap,dict(total),"distinct R",sum(map(len,catalog.values())),flush=True)
```
