```python
from itertools import combinations, permutations
from functools import lru_cache
from collections import Counter
from time import monotonic
import numpy as np
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool

def bits(m):
    while m:
        b=m&-m
        yield b.bit_length()-1
        m^=b

def component(g,S):
    f=c=S&-S
    while f:
        z=0
        for v in bits(f):z|=g[v]
        f=z&S&~c
        c|=f
    return c

def paths(g,k):
    def rec(v,S,p):
        t=g[v]&S
        if len(p)==k-1:
            for w in bits(t):
                if w>p[0]:yield p+(w,)
        else:
            for w in bits(t):yield from rec(w,S&~g[v],p+(w,))
    for i in range(len(g)):
        yield from rec(i,((1<<len(g))-1)^(1<<i),(i,))

def seed(p,b):
    s=len(p)
    return (tuple(x|(1<<(s+i)) for i,x in enumerate(p))+
            tuple((x<<s)|(1<<i)|(1<<(2*s)) for i,x in enumerate(b))+
            ((((1<<s)-1)<<s),))

def extensions(g):
    n=len(g)-1
    F=(1<<(1<<n))-1
    pos=tuple(F//((1<<(1<<i))+1)<<(1<<i) for i in range(n))+(0,)
    for I in combinations(range(n+1),5):
        S=sum(1<<i for i in I)
        deg=[(g[i]&S).bit_count() for i in I]
        if sum(deg) not in (6,8) or max(deg)>2:continue
        end=[]
        while S:
            C=component(g,S)
            S^=C
            A=[i for i in bits(C) if (g[i]&C).bit_count()<=1]
            if len(A)!=(1 if C.bit_count()==1 else 2):break
            end.append(A)
        else:
            if len(end)==1:choices=((i,) for i in end[0])
            elif len(end)==2:choices=((i,j) for i in end[0] for j in end[1])
            else:continue
            for J in choices:
                z=F
                for i in I:z&=pos[i] if i in J else ~pos[i]
                F^=z
    return F

# Verify without dict deduplication that no alternative escape column
# for the same representative mask was lost in turn 13.
EE=[v for v in bits(extensions(seed((0,)*7,(0,)*7)))
    if (v>>7).bit_count()>=2 and v.bit_count()<=7 and (v&127)&~(v>>7)]
assert len(EE)==28 and all((v>>7)==(127^(v&127)) for v in EE)
print("7/7/7 raw escape columns",len(EE),"unique representative masks",
      len({v&127 for v in EE}),flush=True)

class SAT:
    def __init__(self):
        self.pool=IDPool()
        self.sol=Solver(name="cadical195")
        self.t=self.var()
        self.sol.add_clause([self.t])
        self.cache={}
    def var(self):return self.pool.id()
    def add(self,L):
        L=frozenset(L)
        if self.t in L or any(-v in L for v in L):return
        self.sol.add_clause(sorted(L-{-self.t},key=abs))
    def conj(self,L):
        L=frozenset(v for v in L if v!=self.t)
        if -self.t in L or any(-v in L for v in L):return -self.t
        if not L:return self.t
        if len(L)==1:return next(iter(L))
        if L not in self.cache:
            x=self.var()
            self.cache[L]=x
            for v in L:self.add([-x,v])
            self.add([x,*(-v for v in L)])
        return self.cache[L]
    def bound(self,L,k,guard=None):
        k-=L.count(self.t)
        L=[v for v in L if abs(v)!=self.t]
        tail=[] if guard is None else [-guard]
        if k<0:self.add(tail);return
        if k>=len(L):return
        if not k:
            for v in L:self.add([-v]+tail)
        else:
            for c in CardEnc.atmost(L,k,vpool=self.pool,encoding=EncType.seqcounter).clauses:
                self.add(c+tail)
    def lex(self,A,B):
        eq=self.t
        for u,v in zip(A,B):
            if u==v:continue
            self.add([-eq,u,-v])
            eq=self.conj([eq,-self.conj([u,-v]),-self.conj([-u,v])])
    def table(self,variables,rows):
        @lru_cache(None)
        def node(i,seq):
            if not seq:return -self.t
            if len(seq)==1<<(len(variables)-i):return self.t
            l=node(i+1,tuple(v>>1 for v in seq if not v&1))
            r=node(i+1,tuple(v>>1 for v in seq if v&1))
            if l==r:return l
            x=variables[i]
            return -self.conj([-self.conj([-x,l]),-self.conj([x,r])])
        self.add([node(0,tuple(rows))])

def game(G,K,k):
    n=len(G);H=[m|1<<i for i,m in enumerate(G)]
    A=[list(bits(m)) for m in H]
    T=np.full((n,)*k,K,dtype=np.uint32)
    for ax in range(k):
        shp=[1]*k;shp[ax]=n
        T&=np.array([K&~m for m in H],np.uint32).reshape(shp)
    tables=[]
    for i in range(0,n,8):
        a=[0]*256
        for j in range(1,256):
            z=i+(j&-j).bit_length()-1
            a[j]=a[j&(j-1)]|(H[z] if z<n else 0)
        tables.append(np.array(a,np.uint32))
    while T.all():
        U=np.zeros_like(T)
        for j,a in enumerate(tables):U|=a[(T>>(8*j))&255]
        for ax in range(k):
            V=np.moveaxis(U,ax,0)
            U=np.moveaxis(np.stack([np.bitwise_and.reduce(V[L],axis=0) for L in A]),0,ax)
        U&=T
        if np.array_equal(U,T):return False,T
        T=U
    return True,T

def graph(code,s):
    b=[0]*s
    for k,(i,j) in enumerate(combinations(range(s),2)):
        if code>>k&1:b[i]|=1<<j;b[j]|=1<<i
    return tuple(b)

def solve(p,code,seconds):
    s=6;h=12;P=range(s);B=range(s,h);X=range(13,24);R=list(P)+list(X)
    b=graph(code,s);g=seed(p,b)
    assert next(paths(g,6),None) is None
    rows=[]
    for v in bits(extensions(g)):
        M=v>>s;Q=v&63
        if not M or v.bit_count()>7:continue
        if (M.bit_count()==1 and
                (Q&~M).bit_count()>p[(M&-M).bit_length()-1].bit_count()):continue
        rows.append(v)
    f=SAT();t=f.t;E=[[-t]*24 for _ in range(24)]
    try:
        for i,j in combinations(range(24),2):
            if j<=h:v=t if g[i]>>j&1 else -t
            elif i==h:v=-t
            else:v=f.var()
            E[i][j]=E[j][i]=v
        for L in E:f.bound(L,7)
        for z in X:f.table(E[z][:h],rows)
        for z in range(13,23):f.lex(E[z][:h],E[z+1][:h])
        # Simultaneous lex maximum of the 12-by-11 column matrix, in
        # row-major order. Swapping matched twins permutes both P and B.
        for i,j in combinations(P,2):
            if (p[i]^p[j]|b[i]^b[j])&~((1<<i)|(1<<j)):continue
            f.lex([E[v][z] for v in (i,s+i) for z in X],
                  [E[v][z] for v in (j,s+j) for z in X])
        for u in range(24):
            for v in range(24):
                if u!=v:f.add([f.conj([E[u][w],-E[v][w]])
                                for w in range(24) if w not in (u,v)])
        pr={(z,i):f.conj([E[z][s+i]]+[-E[z][s+j] for j in P if j!=i])
            for z in X for i in P}
        if not any(p):
            for z,w in combinations(X,2):
                for i in P:
                    for j in P:
                        if i!=j:f.add([-pr[z,i],-pr[w,j],-E[z][w]])
        holes=[]
        # With h parked, each x needs a hole outside N[x] in R. Mark
        # its vertices and enforce degree exactly two, triangle-free.
        for x in R+list(B):
            D={z:f.var() for z in R if x!=z and E[x][z]!=t}
            holes.append(D)
            f.bound([-v for v in D.values()],len(D)-4)
            f.bound(list(D.values()),6)
            for z,v in D.items():
                f.add([-v,-E[x][z]])
                L=[f.conj([D[w],E[z][w]]) for w in D if z!=w]
                f.bound(L,2,v)
                f.bound([-u for u in L],len(L)-2,v)
        end=monotonic()+seconds
        stats=Counter()
        allv=(1<<24)-1
        while monotonic()<end:
            f.sol.conf_budget(500)
            sat=f.sol.solve_limited()
            if sat is None:continue
            if not sat:return "UNSAT",dict(stats),len(rows)
            pos=set(f.sol.get_model())
            G=[sum(1<<j for j,v in enumerate(a) if v in pos) for a in E]
            stats['models']+=1;changed=False
            for D in holes:
                W=[z for z,v in D.items() if v in pos]
                for i,j,k in combinations(W,3):
                    if G[i]>>j&1 and G[i]>>k&1 and G[j]>>k&1:
                        f.add([-D[i],-D[j],-D[k],-E[i][j],-E[i][k],-E[j][k]])
                        changed=True
            for x in range(24):
                rem=allv&~(G[x]|1<<x)
                while rem:
                    K=component(G,rem);rem^=K
                    if K.bit_count()>=10:continue
                    f.add([E[x][u] for u in bits(K)]+[
                        f.conj([-E[x][v],-f.conj([-E[u][v] for u in bits(K)])])
                        for v in range(24) if v!=x and not (K>>v&1)])
                    stats['small-comp']+=1;changed=True
            cls=set()
            for a in paths(G,6):
                cls.add(frozenset(v for i,j in combinations(range(6),2)
                    for v in [(-1 if j==i+1 else 1)*E[a[i]][a[j]]] if v!=-t))
            if cls:
                for c in sorted(cls,key=lambda a:(len(a),tuple(sorted(a))))[:700]:
                    f.add(c)
                changed=True;stats['path-models']+=1
            if changed:continue
            stats['P6-free']+=1
            cops,T=game(G,allv,3)
            if not cops:
                # Store the unordered restriction: kernels on ordered
                # triples are invariant under coordinate permutations.
                from itertools import combinations_with_replacement
                print("COUNTEREXAMPLE masks",G,"P5/P6 sets",
                      *[sum(1 for _ in paths(G,k)) for k in (5,6)],
                      "triangle-free? ",not any(G[i]&G[j] for i in range(24)
                                                for j in bits(G[i])),
                      "three-cop kernel lex multiset order",
                      [int(T[c]) for c in combinations_with_replacement(range(24),3)],flush=True)
                return "EVADES",dict(stats),len(rows)
            f.add([(-1 if G[i]>>j&1 else 1)*E[i][j] for i,j in combinations(range(24),2)
                   if abs(E[i][j])!=t])
        return "TIME",dict(stats),len(rows)
    finally:
        f.sol.delete()

jobs=[((62,61,59,55,47,31),a) for a in (32256,28672,16384,0)]
jobs+=[((56,0,0,49,41,25),4035)]
jobs+=[((0,)*6,a) for a in (28706,28704,28672,26113,26112,24610,24608,24576,
                            16897,16896,16384,0)]
end=monotonic()+260
ledger=[]
for p,b in jobs:
    if monotonic()>end:break
    out=solve(p,b,min(12,max(.1,end-monotonic())))
    ledger.append(out[0])
    print("(7,6,6)",p,b,out,flush=True)
    if out[0]=="EVADES":break
print("processed status counts",dict(Counter(ledger)),"not attempted",jobs[len(ledger):],flush=True)
```
