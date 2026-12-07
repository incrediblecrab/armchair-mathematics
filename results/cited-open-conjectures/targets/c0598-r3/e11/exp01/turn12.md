```python
from itertools import combinations, combinations_with_replacement
from collections import Counter
from functools import lru_cache
from time import monotonic
import networkx as nx
import numpy as np
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool

# (Delta,d,s)=(7,7,7): every transversal is independent by turn 3.
# In a minimum-order counterexample every p_i needs a neighbor outside
# N[b_i]. This must be a SHARED extra, since different private groups
# are anticomplete and there are no unselected h-neighbors. Such a shared
# extra often uses up its degree meeting the other private groups forced
# by the same P5. Keep its actual incidences, not the union of the
# incidences of several individually possible extras.
def bits(x):
    while x:
        b=x&-x
        yield b.bit_length()-1
        x^=b

def comp(g,S):
    f=c=S&-S
    while f:
        z=0
        for v in bits(f): z|=g[v]
        f=z&S&~c
        c|=f
    return c

def paths(g,k):
    def rec(v,S,p):
        t=g[v]&S
        if len(p)==k-1:
            for w in bits(t):
                if w>p[0]: yield p+(w,)
        else:
            for w in bits(t):
                yield from rec(w,S&~g[v],p+(w,))
    for i in range(len(g)):
        yield from rec(i,((1<<len(g))-1)^(1<<i),(i,))

def extensions(g):
    # Bit t describes adjacency to the first 14 vertices. h is missed.
    W=1<<14
    full=(1<<W)-1
    pos=[(full//((1<<(1<<i))+1))<<(1<<i) for i in range(14)]+[0]
    valid=full
    for I in combinations(range(15),5):
        S=sum(1<<i for i in I)
        deg=[(g[i]&S).bit_count() for i in I]
        if max(deg)>2 or sum(deg) not in (6,8): continue
        ends=[]
        while S:
            C=comp(g,S)
            S^=C
            L=[v for v in bits(C) if (g[v]&C).bit_count()<=1]
            if len(L)!=(1 if C.bit_count()==1 else 2): break
            ends.append(L)
        else:
            if len(ends)==1: A=((v,) for v in ends[0])
            elif len(ends)==2: A=((u,v) for u in ends[0] for v in ends[1])
            else: continue
            for J in A:
                z=valid
                for i in I: z &= pos[i] if i in J else ~pos[i]
                valid^=z
    return valid

class Formula:
    def __init__(self):
        self.pool=IDPool()
        self.sol=Solver(name="g4")
        self.t=self.var()
        self.sol.add_clause([self.t])
        self.cache={}
    def var(self): return self.pool.id()
    def add(self,L):
        L=set(L)
        if self.t in L or any(-v in L for v in L): return
        L.discard(-self.t)
        self.sol.add_clause(sorted(L,key=abs))
    def conj(self,L):
        L=frozenset(v for v in L if v!=self.t)
        if -self.t in L or any(-v in L for v in L): return -self.t
        if not L: return self.t
        if len(L)==1: return next(iter(L))
        if L not in self.cache:
            x=self.var()
            self.cache[L]=x
            for v in L: self.add([-x,v])
            self.add([x,*(-v for v in L)])
        return self.cache[L]
    def bound(self,L,k):
        k-=L.count(self.t)
        L=[v for v in L if abs(v)!=self.t]
        if k<0: self.add([]);return
        if k>=len(L): return
        if k==0:
            for v in L: self.add([-v])
        else:
            for q in CardEnc.atmost(L,k,vpool=self.pool,encoding=EncType.seqcounter).clauses:
                self.add(q)
    def lex(self,A,B):
        eq=self.t
        for u,v in zip(A,B):
            self.add([-eq,u,-v])
            eq=self.conj([eq,-self.conj([u,-v]),-self.conj([-u,v])])
    def table(self,variables,rows):
        # Reduced ordered decision diagram for this exact single column.
        @lru_cache(None)
        def node(i,seq):
            if not seq:return -self.t
            if len(seq)==1<<(len(variables)-i):return self.t
            lo=node(i+1,tuple(v>>1 for v in seq if not v&1))
            hi=node(i+1,tuple(v>>1 for v in seq if v&1))
            if lo==hi:return lo
            u=variables[i]
            return -self.conj([-self.conj([-u,lo]),-self.conj([u,hi])])
        self.add([node(0,tuple(rows))])

def win(G,K,k):
    n=len(G)
    H=[a|1<<i for i,a in enumerate(G)]
    A=[list(bits(m)) for m in H]
    T=np.full((n,)*k,K,dtype=np.uint32)
    for ax in range(k):
        shape=[1]*k;shape[ax]=n
        T &= np.array([K&~m for m in H],dtype=np.uint32).reshape(shape)
    tables=[]
    for i in range(0,n,8):
        tab=[0]*256
        for j in range(1,256):
            z=i+(j&-j).bit_length()-1
            tab[j]=tab[j&(j-1)]|(H[z] if z<n else 0)
        tables.append(np.array(tab,dtype=np.uint32))
    while T.all():
        U=np.zeros_like(T)
        for i,tab in enumerate(tables): U|=tab[(T>>(8*i))&255]
        for ax in range(k):
            V=np.moveaxis(U,ax,0)
            U=np.moveaxis(np.stack([np.bitwise_and.reduce(V[a],axis=0) for a in A]),0,ax)
        U &= T
        if np.array_equal(U,T):return False,T
        T=U
    return True,T

def solve(B,limit):
    P=range(7); L=range(7,14); X=range(15,24); R=list(P)+list(X)
    g=tuple(1<<(7+i) for i in P)+tuple(1<<i|z<<7|1<<14 for i,z in enumerate(B))+(127<<7,)
    valid=extensions(g)
    rows=[]
    for v in bits(valid):
        M=v>>7;Q=v&127
        if not M or v.bit_count()>7:continue
        if M.bit_count()==1 and Q&~M:continue
        rows.append(v)
    escape=set(i for v in rows for i in bits((v&127)&~(v>>7)))
    if len(escape)!=7:return "no-escape-column",{},None
    f=Formula();t=f.t;E=[[-t]*24 for _ in range(24)]
    try:
        for i,j in combinations(range(24),2):
            if j<15: w=t if (g[i]>>j)&1 else -t
            elif i==14:w=-t
            else:w=f.var()
            E[i][j]=E[j][i]=w
        for i in range(24):f.bound(E[i],7)
        for z in X:
            f.table(E[z][:14],rows)
        for u,v in zip(X,range(16,24)):
            f.lex(E[u][:7]+E[u][7:14],E[v][:7]+E[v][7:14])
        # Every vertex has a distinguishing neighbor against every fold
        # target; conditional only on the supplied through-23 census.
        for u in range(24):
            for v in range(24):
                if u!=v:
                    f.add([f.conj([E[u][w],-E[v][w]])
                           for w in range(24) if w not in (u,v)])
        pr={}
        for z in X:
            for i in P:
                pr[z,i]=f.conj([E[z][7+i]]+[-E[z][7+j] for j in P if j!=i])
        for z,w in combinations(X,2):
            for i in P:
                for j in P:
                    if i!=j:f.add([-pr[z,i],-pr[w,j],-E[z][w]])
        # Parked h implies each component of R needs >=3 cops in a
        # minimum graph. R has order 16, so R is connected. For each
        # stationary x in R, some component of R-N[x] has a hole.
        # Use the necessary weaker condition that it contains a cycle
        # of order >=4 induced as a 2-regular triangle-free vertex set.
        holes=[]
        for x in R+list(L):
            vs=[z for z in R if x!=z and E[x][z]!=t]
            D={z:f.var() for z in vs}
            holes.append(D)
            f.bound([-u for u in D.values()],len(D)-4)
            f.bound(list(D.values()),6)
            for z,u in D.items():
                f.add([-u,-E[x][z]])
                a=[f.conj([D[w],E[z][w]]) for w in vs if w!=z]
                # A selected vertex must have >=2 selected neighbors;
                # <=2 and triangle-free are imposed on models as needed.
                for w in range(len(a)):
                    f.add([-u]+a[:w]+a[w+1:])
        stats=Counter()
        end=monotonic()+limit
        while monotonic()<end:
            f.sol.conf_budget(500)
            ok=f.sol.solve_limited()
            if ok is None:continue
            if not ok:return "UNSAT",dict(stats),None
            pos=set(f.sol.get_model())
            G=[sum(1<<j for j,v in enumerate(a) if v in pos) for a in E]
            stats['models']+=1; changed=False
            for D in holes:
                C=sum(1<<z for z,u in D.items() if u in pos)
                for z in bits(C):
                    A=G[z]&C
                    if A.bit_count()>2:
                        a,b,c=list(bits(A))[:3]
                        f.add([-D[z],-D[a],-D[b],-D[c],-E[z][a],-E[z][b],-E[z][c]])
                        changed=True
                    for a,b in combinations(bits(A),2):
                        if z<a<b and G[a]>>b&1:
                            f.add([-D[z],-D[a],-D[b],-E[z][a],-E[z][b],-E[a][b]])
                            changed=True
            F=(1<<24)-1
            for x in range(24):
                free=F&~(G[x]|1<<x)
                pending=free
                while pending:
                    K=comp(G,pending);pending^=K
                    if K.bit_count()>=10:continue
                    # For this same small set to remain an isolated
                    # component is impossible, even if it splits further.
                    f.add([E[x][u] for u in bits(K)]+[
                        f.conj([-E[x][v],-f.conj([-E[u][v] for u in bits(K)])])
                        for v in range(24) if v!=x and not (K>>v&1)])
                    stats['small-comp']+=1;changed=True
            cls=set()
            for p in paths(G,6):
                cls.add(frozenset(q for i,j in combinations(range(6),2)
                    for q in [(-1 if j==i+1 else 1)*E[p[i]][p[j]]] if q!=-t))
            if cls:
                for q in sorted(cls,key=lambda a:(len(a),tuple(sorted(a))))[:700]:
                    f.add(q)
                stats['path-models']+=1
                changed=True
            if changed:continue
            stats['full-P6-free']+=1
            cops,T=win(G,F,3)
            if not cops:
                return "COUNTEREXAMPLE",dict(stats),(G,T.tolist())
            # This is a concrete graph, not its whole root. Block only
            # its actual unknown edges and keep looking.
            f.add([(-1 if G[i]>>j&1 else 1)*E[i][j]
                   for i,j in combinations(range(24),2) if abs(E[i][j])!=t])
        return "TIME",dict(stats),None
    finally:
        f.sol.delete()

atlas=[a for a in nx.graph_atlas_g() if len(a)==7]
jobs=[525,530,536,374,384,387,388,402,243,258,263,287,293,373,146,147,161,
      178,188,208,209,242,81,82,84,90,114,137,138,143,145,40,41,45,55,60,73,
      76,79,19,30,32,33,34,36,39,9,10,11,14,15,17,18,4,5,7,8,2,3,1,0]
# Interleave sparse and dense leaf graphs; an unstarted job is not UNSAT.
jobs=[v for i in range((len(jobs)+1)//2) for v in
      ([jobs[i],jobs[-1-i]] if 2*i+1<len(jobs) else [jobs[i]])]
end=monotonic()+263
ledger={}
for j in jobs:
    if monotonic()>end:break
    a=atlas[j];B=tuple(sum(1<<w for w in a[v]) for v in range(7))
    result,stats,cert=solve(B,min(4,max(.1,end-monotonic())))
    ledger[j]=result
    print("leaf atlas",j,result,stats,flush=True)
    if cert is not None:
        G,T=cert
        print("adjacency",G,"P5/P6",*[sum(1 for _ in paths(G,k)) for k in (5,6)],
              "ordered three-cop evasion masks",T,flush=True)
        break
print("status counts",dict(Counter(ledger.values())),"unstarted",[j for j in jobs if j not in ledger],flush=True)
```
