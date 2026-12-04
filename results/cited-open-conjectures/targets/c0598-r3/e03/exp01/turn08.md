```python
from itertools import combinations as C
from collections import Counter, defaultdict
from functools import lru_cache
import time, networkx as nx
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

# Catalogue minimum (12-vertex) resistant components for the single-guard
# filter used in the two-cycle search. The robber's territory is held FIXED
# when testing connectors; this is not a guard rejection of graph extensions.
def bits(m):
    while m:
        b=m&-m
        yield b.bit_length()-1
        m-=b

def comp(A,S):
    seen=front=S&-S
    while front:
        z=0
        for i in bits(front): z|=A[i]
        front=z&S&~seen; seen|=front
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
            for x in bits(U):
                N=(A[x]|1<<x)&U
                if any(not N&~(A[y]|1<<y) for y in bits(N^(1<<x))):
                    U^=1<<x; break
            else: return False
    return True

def trap2(A,F):
    n=len(A); N=[z|1<<i for i,z in enumerate(A)]
    I=[tuple(bits(z)) for z in N]
    T=[[F&~(a|b) for b in N] for a in N]
    while True:
        @lru_cache(None)
        def reply(m):
            s=0
            for v in bits(m): s|=N[v]
            return s
        D=[[reply(z) for z in row] for row in T]
        U=[row[:] for row in T]
        for j in range(n):
            col=[row[j] for row in D]
            for i in range(n):
                t=F
                for a in I[i]: t&=col[a]
                D[i][j]=t
        for i,row in enumerate(D):
            for j in range(i,n):
                t=T[i][j]
                for b in I[j]: t&=row[b]
                U[i][j]=U[j][i]=t
        if U==T: return [U[i][j] for i in range(n) for j in range(i,n)]
        T=U

def graph(A):
    G=nx.Graph(); G.add_nodes_from(range(len(A)))
    G.add_edges_from((i,j) for i in G for j in bits(A[i]) if j>i)
    return G

class Task:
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

    def __init__(self,h):
        self.h=h; self.top=1; self.Z=Counter()
        self.s=Solver(name="cadical195"); self.s.add_clause([1])
        V=self.V=range(13); self.F=8190
        E=self.E=[[-1]*13 for i in V]; self.free=[]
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
        for i in range(h+1,12):
            W=[z for z in V if z not in (i,i+1)]
            self.lex([E[i][z] for z in W],[E[i+1][z] for z in W])
        self.add(E[0][12])
        for a,b in C(V,2):
            self.add(*(self.both(-E[a][i],-E[b][i]) for i in range(1,13) if i not in (a,b)))
        for i in V:
            W=[-E[i][j] for j in range(1,13) if j!=i]
            k=4-W.count(1); X=[v for v in W if abs(v)>1]
            if k>len(X): self.add()
            elif k>0:
                z=CardEnc.atleast(X,bound=k,top_id=self.top,encoding=EncType.seqcounter)
                self.top=max(self.top,z.nv); self.s.append_formula(z.clauses)
        for i in range(1,13):
            for j in range(1,13):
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
        self.s.append_formula(cuts)

    def cutguard(self,A,a,R):
        S=R; needed=set(); E=self.E
        while S:
            for v in bits(S):
                N=A[v]&S
                if all(not N&~(A[x]|1<<x) for x in bits(N)): break
            else:
                self.add(*(E[a][i] if R&(1<<i) else -E[a][i] for i in range(1,13) if i!=a),
                         *(-E[i][j] if A[i]&(1<<j) else E[i][j] for i,j in C(bits(R),2)))
                return
            S^=1<<v
            for x in bits(S&~N): needed.add(E[v][x])
            for x,y in C(bits(N),2): needed.add(-E[x][y])
        self.add(*(-E[a][i] for i in range(1,13) if i!=a and not R&(1<<i)),*needed)

    def run(self,end):
        E=self.E; V=self.V; F=self.F
        while time.monotonic()<end:
            if not self.s.solve(): return "EXHAUSTED"
            m={i for i in self.s.get_model() if i>0}
            A=[sum(1<<j for j in V if E[i][j] in m) for i in V]
            self.Z["models"]+=1; S=comp(A,F)
            if S!=F:
                self.add(*(E[i][j] for i in bits(S) for j in bits(F^S)))
                continue
            ps=paths(A,5,0,60)+paths(A,6,lim=60)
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
            T=trap2(A,F); self.Z["tables"]+=1
            if all(T):
                self.Z["resistant"]+=1
                B=tuple(z>>1 for z in A[1:]); G=graph(B)
                sig=tuple(sorted((d, nx.triangles(G,v)) for v,d in G.degree()))
                for H,D in catalog[sig]:
                    if nx.is_isomorphic(G,H): break
                else: catalog[sig].append((G,B))
            self.add(*(-e if e in m else e for e in self.free))
        return "PARTIAL"

t0=time.monotonic(); catalog=defaultdict(list)
for h in (4,5,6):
    g=Task(h); status=g.run(t0+190)
    print("minimum residual |R|=12, H",h,status,dict(g.Z),flush=True)
    g.s.delete()
classes=[D for group in catalog.values() for H,D in group]
print("distinct unrooted R:",len(classes),flush=True)
for B in classes:
    if time.monotonic()>t0+255: break
    good=[]
    for m in range(1,4096):
        A=[e|((1<<12) if m&(1<<i) else 0) for i,e in enumerate(B)]+[m]
        if guard(A,4095^m) or paths(A,5,12,1) or paths(A,6,lim=1): continue
        if all(trap2(A,4095)): good.append(m)
    both=Counter()
    for i,x in enumerate(good):
        for y in good[i:]:
            for xy in (0,1):
                # Include v explicitly in path tests; use only R+x+y for the roamers.
                S=[b|(((x>>j)&1)<<12)|(((y>>j)&1)<<13) for j,b in enumerate(B)]
                S+=[x|(xy<<13),y|(xy<<12)]
                A=S[:12]+[S[12]|1<<14,S[13]|1<<14,(1<<12)|(1<<13)]
                if paths(A,6,lim=1): continue
                if all(trap2(S,4095)): both[(xy,x==y)]+=1
    print("R masks",B,"degree",sorted(z.bit_count() for z in B),
          "resistant connector masks",good,"unordered coexisting pairs (xy,equal)",dict(both),flush=True)
```
