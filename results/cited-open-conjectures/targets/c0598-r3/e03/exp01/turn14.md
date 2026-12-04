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
        R=fr=S&-S
        while fr:
            z=0
            for v in bits(fr): z|=A[v]
            fr=z&S&~R; R|=fr
        yield R
        S^=R

def paths(A,k,lim=0):
    out=[]
    def visit(p,W):
        v=p[-1]
        if len(p)==k:
            if p[0]<v: out.append(p)
            return
        for w in bits(A[v]&W):
            visit(p+(w,),W&~A[v]&~(1<<w))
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

def trap(A,t,F):
    n=len(A); N=[z|1<<v for v,z in enumerate(A)]
    I=[list(bits(m)) for m in N]
    T=np.full((n,)*t,F,dtype=np.uint32)
    for i in range(t):
        sh=[1]*t; sh[i]=n
        T&=np.array([F&~m for m in N],dtype=np.uint32).reshape(sh)
    rounds=0
    while True:
        D=np.zeros_like(T)
        for v in bits(F): D|=((T>>v)&1)*np.uint32(N[v]&F)
        for i in range(t):
            X=np.moveaxis(D,i,0)
            D=np.moveaxis(np.stack([np.bitwise_and.reduce(X[J],axis=0) for J in I]),0,i)
        U=T&D
        if np.array_equal(T,U):
            return [int(T[p]) for p in CW(range(n),t)],rounds
        T=U; rounds+=1

def certify(A,h):
    n=len(A); V=range(n); F=(1<<n)-1
    assert next(components(A,F))==F
    hist=[len(paths(A,k)) for k in range(2,7)]
    assert hist[-1]==0 and hist[-2]>0
    print("full graph:",A,"anchor 0..4, H 5..",4+h,"P2..P6",hist,flush=True)
    N=[z|1<<i for i,z in enumerate(A)]
    checks=Counter(); fixed=[]
    for a,b in C(V,2):
        R=F&~(N[a]|N[b])
        assert not guard(A,R)
        T,_=trap(A,1,R)
        if all(T): checks["two_parked_fail"]+=1
        else: checks["two_parked_win_using_exterior"]+=1; fixed.append((a,b))
    for a in V:
        T,_=trap(A,2,F&~N[a])
        checks["one_parked_fails" if all(T) else "one_parked_wins"]+=1
    print("stationary-guard exact games with roaming cops allowed everywhere:",dict(checks),
          "first successful fixed pairs",fixed[:4],flush=True)
    for t in (2,3):
        T,r=trap(A,t,F)
        print(t,"cops, placements/evading placements/evading states/iterations",
              len(T),sum(map(bool,T)),sum(z.bit_count() for z in T),r,flush=True)
        if t==3 and all(T): print("COUNTEREXAMPLE trap",T,flush=True)
    return A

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
        z=(CardEnc.atleast if least else CardEnc.atmost)(X,bound=k,top_id=self.top,encoding=EncType.seqcounter)
        self.top=max(self.top,z.nv)
        for c in z.clauses: self.add(-g,*c)
    def lex(self,L,R):
        g=1
        for a,b in zip(L,R):
            if a==b: continue
            self.add(-g,-a,b)
            v=self.var(); self.add(-g,a,b,v); self.add(-g,-a,-b,v); g=v

    def __init__(self,n,h,cap=None):
        self.n=n; self.h=h; self.Z=Counter(); self.top=1
        self.s=Solver(name="cadical195"); self.s.add_clause([1])
        self.V=V=range(n); self.F=(1<<n)-1; B=5+h; self.free=[]
        E=self.E=[[-1]*n for _ in V]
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
        if cap is not None:
            for i in V: self.bound(E[i],cap,False)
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
                    z=-E[x][y] if i==len(p)-1 else E[x][y]
                    if z==1: break
                    if z!=-1: new.append(z)
                else:
                    if len(new)<=(14,9,7)[u]: visit(p+(y,),new,u)
        visit((),[],0); self.s.append_formula(cuts)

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
            S=next(components(A,F))
            if S!=F:
                self.add(*(E[i][j] for i in bits(S) for j in bits(F^S)))
                continue
            ps=paths(A,6,60)
            if ps:
                for q in ps:
                    self.add(*(-E[x][y] if j==i+1 else E[x][y] for i,x in enumerate(q)
                               for j,y in enumerate(q) if i<j))
                continue
            cut=False
            for a,b in self.G:
                R=F&~(A[a]|A[b]|1<<a|1<<b)
                if guard(A,R): self.cutguard(A,(a,b),R); cut=True
            if cut: self.Z["guard_win"]+=1; continue
            if paths(A,5,1):
                certify(A,self.h)
                return "GUARD_FILTER_SURVIVOR"
            self.add(*(-e if e in m else e for e in self.free))
        return "PARTIAL"

end=time.monotonic()+273
for n,h,cap,secs in [(16,4,None,38),(16,5,None,24),(16,6,None,20),
                     (17,4,None,44),(17,5,None,28),(18,4,6,94),(18,5,7,30)]:
    if time.monotonic()>end-5: break
    g=Search(n,h,cap)
    status=g.run(min(end,time.monotonic()+secs))
    print("n,h,degree cap",n,h,cap,status,dict(g.Z),flush=True)
    g.s.delete()
    if status=="GUARD_FILTER_SURVIVOR": break
```
