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

def game(cops,rob,cover,t):
    # Robber labels may outnumber cop labels by one (an exterior component).
    n=len(cops); F=(1<<len(rob))-1
    I=[list(bits(m)) for m in cops]
    T=np.full((n,)*t,F,dtype=np.uint32)
    for i in range(t):
        sh=[1]*t; sh[i]=n
        T&=np.array([F^m for m in cover],dtype=np.uint32).reshape(sh)
    rounds=0
    while True:
        D=np.zeros_like(T)
        for v in range(len(rob)): D|=((T>>v)&1)*np.uint32(rob[v])
        for i in range(t):
            X=np.moveaxis(D,i,0)
            D=np.moveaxis(np.stack([np.bitwise_and.reduce(X[J],axis=0) for J in I]),0,i)
        U=T&D
        if np.array_equal(T,U): return T,rounds
        T=U; rounds+=1

cat=[
 ((3602,2437,1610,3348,809,3280,2852,1826,218,213,173,107),(201,293,554,1106,2196,3840)),
 ((3618,2437,1802,3220,2856,1425,3968,618,118,213,109,91),(213,618,725,746,3968,4032))]
sink_ok=True
for f,(B,M) in enumerate(cat):
    count=Counter()
    for subset in range(1,64):
        for empty in (0,1):
            X=[m for i,m in enumerate(M) if subset&(1<<i)]+([0] if empty else [])
            n=13+len(X); sink=1<<n; ext=((1<<n)-1)^8191
            N=[b|1<<i for i,b in enumerate(B)]+[(1<<12)|ext]+[0]*len(X)
            for i,m in enumerate(X,13):
                N[i]=m|(1<<i)|(1<<12)
                for j in bits(m): N[j]|=1<<i
            for i,j in C(range(13,n),2):
                if f==0 and X[i-13] and X[j-13]:
                    N[i]|=1<<j; N[j]|=1<<i
            cov=N[:]; rob=N[:]+[ext|sink]
            cov[12]|=sink
            for i in range(13,n):
                cov[i]=(cov[i]&~(1<<i))|sink
                rob[i]|=ext|sink
            # If the robber is in another component and a cop is at v or a
            # neighbor, the cop parks at v now; the other two win there.
            T,t=game(N,rob,cov,3)
            wins=not np.all(T); count[wins,t]+=1
            sink_ok &= wins
    print("R",f,"other easy components allowed: (three cops win, iterations)",dict(count),flush=True)

def components(A,S):
    while S:
        R=F=S&-S
        while F:
            z=0
            for i in bits(F): z|=A[i]
            F=z&S&~R; R|=F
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

class Case:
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
        self.V=V=range(n); self.F=(1<<n)-1; base=5+h; self.free=[]
        E=self.E=[[-1]*n for _ in V]
        for i,j in C(V,2):
            if j<5: e=1 if j-i in (1,4) else -1
            elif 5<=i<j<base: e=1 if j-i in (1,h-1) else -1
            elif i in (0,2) and 5<=j<base: e=-1
            else: e=self.var(); self.free.append(e)
            E[i][j]=E[j][i]=e
        seq=[(i,5+j) for j in range(h) for i in (1,3,4)]+list(C(V,2))
        L=[E[i][j] for i,j in seq]
        for t in range(h):
            for d in (-1,1):
                for flip in (0,1):
                    p=[(2-i)%5 if flip and i<5 else 5+(t+d*(i-5))%h if 5<=i<base else i for i in V]
                    self.lex(L,[E[p[i]][p[j]] for i,j in seq])
        for x,y in C(range(base,n),2):
            I=[i for i in V if i not in (x,y)]
            self.lex([E[x][i] for i in I],[E[y][i] for i in I])
        for i in V: self.bound(E[i],n-14,False)
        for i in V:
            for j in V:
                if i!=j: self.add(*(self.both(E[i][w],-E[j][w]) for w in V if w not in (i,j)))
        self.G=G={}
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
                u=t+(y>=base)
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
            cc=list(components(A,F))
            if len(cc)>1:
                for S in cc: self.add(*(E[i][j] for i in bits(S) for j in bits(F^S)))
                self.Z["disconnected"]+=1; continue
            cut=False
            for v in V:
                R=F&~(A[v]|1<<v); cc=list(components(A,R))
                if any(S.bit_count()>=(13 if sink_ok and self.n<=25 else 12) for S in cc): continue
                cl=[-E[v][i] for i in bits(A[v])]
                for k,S in enumerate(cc):
                    for U in cc[:k]: cl.extend(E[i][j] for i in bits(S) for j in bits(U))
                self.add(*cl); cut=True
            if cut: self.Z["small"]+=1
            ps=paths(A,6,96)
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
                N=[z|1<<i for i,z in enumerate(A)]
                T,t=game(N,N,N,3); self.Z["trap_tests"]+=1
                if np.all(T):
                    print("COUNTEREXAMPLE",A,"path counts",hist,"T",[int(T[p]) for p in CW(V,3)],flush=True)
                    return "FOUND"
            self.add(*(-e if e in m else e for e in self.free))
        return "PARTIAL"

end=time.monotonic()+261
for n,h in [(19,4),(19,5),(20,4),(20,5),(20,6),(21,6),(21,5),(21,4)]:
    if time.monotonic()>end-6: break
    t=time.monotonic(); g=Case(n,h); s=g.run(min(end,time.monotonic()+(82 if n==19 else 62)))
    print(n,h,s,dict(g.Z),"sec",round(time.monotonic()-t,2),flush=True)
    g.s.delete()
    if s=="FOUND": break
```
