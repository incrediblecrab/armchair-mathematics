```python
from itertools import combinations as C, combinations_with_replacement as CW
from collections import Counter
import time, numpy as np
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

# Close the low-maximum-degree branches at order 20. Park a cop at
# a maximum-degree v; choose a resistant component R and a connector x
# from N(v). Minimize |R| by folds inside R, testing dominance in R+x
# (not merely R). The reduced component stays connected and x still meets it.
# A cop on a nonadjacent fold image guards every exit from the original;
# the second roaming cop can approach. Thus resistance survives the fold.
# The resulting x has 2..Delta-1 neighbors: with just one neighbor r,
# absence of a rooted P5 at x implies each component outside N[r] is
# dominated by any neighbor of r that touches that component.
def bits(m):
    while m:
        b=m&-m
        yield b.bit_length()-1
        m-=b

def cc(A,S):
    while S:
        R=fr=S&-S
        while fr:
            z=0
            for i in bits(fr): z|=A[i]
            fr=z&S&~R; R|=fr
        yield R
        S^=R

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
    for S in cc(A,R):
        while S&(S-1):
            for i in bits(S):
                N=(A[i]|1<<i)&S
                if any(not N&~(A[j]|1<<j) for j in bits(N^(1<<i))):
                    S^=1<<i; break
            else: return False
    return True

def trap(A,F):
    n=len(A); N=[z|1<<i for i,z in enumerate(A)]
    I=[list(bits(m)) for m in N]
    V=np.asarray([F&~m for m in N],dtype=np.uint32)
    T=V[:,None]&V[None,:]
    while True:
        D=np.zeros_like(T)
        for v in bits(F): D|=((T>>v)&1)*np.uint32(N[v]&F)
        for axis in (0,1):
            X=np.moveaxis(D,axis,0)
            D=np.moveaxis(np.stack([np.bitwise_and.reduce(X[J],axis=0) for J in I]),0,axis)
        U=T&D
        if np.array_equal(T,U): return [int(T[p]) for p in CW(range(n),2)]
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

    def __init__(self,m,h,d,t):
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
        for i in range(1,m+1):
            self.bound(E[i],d,False)
            for j in range(1,m+1):
                if i!=j: self.add(*(self.both(E[i][w],-E[j][w]) for w in V if w not in (i,j)))
        for a,b in C(V,2):
            self.add(*(self.both(-E[a][i],-E[b][i]) for i in range(1,m+1) if i not in (a,b)))
        for a in V:
            self.bound((-E[a][i] for i in range(1,m+1) if i!=a),4)
        # Each vertex has distance <=3 from x, since a shortest 4-edge
        # prefix from x would be a rooted induced P5. Encode the witnesses.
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
            U=next(cc(A,F))
            if U!=F:
                self.add(*(E[i][j] for i in bits(U) for j in bits(F^U))); continue
            ps=paths(A,6,lim=48)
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
            T=trap(A,F); self.Z["tables"]+=1
            if all(T):
                print("LOCAL RESISTANT, not a counterexample:",A,"root",0,"T",T,flush=True)
                return "RESISTANT"
            self.add(*(-e if e in m else e for e in self.free))
        return "PARTIAL"

end=time.monotonic()+274
# |R|<=11 exhausted above; both possible 12-vertex kernels are 5-regular
# internally, so attaching x would give degree >=6. For order n and max
# degree d one only needs m<=n-d-1. A maximum degree <=2 is trivial.
for m,d in [(13,5),(14,5),(15,4),(16,3),(15,5),(16,4),(17,3)]:
    results=Counter(); total=Counter()
    for h in (6,5,4):
        for t in range(2,d):
            start=time.monotonic()
            if start>end-5: break
            g=Local(m,h,d,t)
            s=g.run(min(end,time.monotonic()+12))
            results[s]+=1; total.update(g.Z)
            print("m,d,h,t",m,d,h,t,s,dict(g.Z),"sec",round(time.monotonic()-start,2),flush=True)
            g.s.delete()
    print("summary",m,d,dict(results),"of",3*(d-2),dict(total),flush=True)
    if time.monotonic()>end-5: break
```
