```python
from itertools import combinations, combinations_with_replacement, permutations, product
from functools import lru_cache
from collections import Counter
from time import monotonic
import networkx as nx
import numpy as np
from pysat.solvers import Solver
from pysat.formula import IDPool
from pysat.card import CardEnc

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

def paths(g):
    def rec(v,S,p):
        t=g[v]&S
        if len(p)==5:
            for w in bits(t):
                if w>p[0]:yield p+(w,)
        else:
            for w in bits(t):yield from rec(w,S&~g[v],p+(w,))
    for i in range(len(g)):
        yield from rec(i,((1<<len(g))-1)^(1<<i),(i,))

def graph(s,code):
    g=[0]*s
    for k,(i,j) in enumerate(combinations(range(s),2)):
        if code>>k&1:g[i]|=1<<j;g[j]|=1<<i
    return tuple(g)

def seed(p,b):
    s=len(p)
    return (tuple(x|(1<<(s+i)) for i,x in enumerate(p))+
            tuple((x<<s)|(1<<i)|(1<<(2*s)) for i,x in enumerate(b))+
            ((((1<<s)-1)<<s),))

@lru_cache(None)
def forests(n):
    if not n:return ((),)
    return tuple((t,)+r for k in range(1,n+1) for a in forests(k-1)
                 for t in [(k,a)] for r in forests(n-k) if not r or t<=r[0])

def core(f):
    A=[]
    def walk(t,m):
        i=len(A);A.append(m)
        for u in t[1]:walk(u,m|1<<i)
    for t in f:walk(t,0)
    return tuple(sum(1<<j for j in range(len(A)) if i!=j and
                     not ((A[i]>>j|A[j]>>i)&1)) for i in range(len(A)))

def roots(d,s):
    out=[];pair=list(combinations(range(s),2))
    for forest in forests(s):
        p=core(forest)
        force=sum(1<<k for k,(i,j) in enumerate(pair)
                  if not (p[i]>>j&1) and p[i]!=p[j])
        if 2*force.bit_count()>6*s-23+d:continue
        aut=[tuple(pair.index(tuple(sorted((pi[i],pi[j])))) for i,j in pair)
             for pi in permutations(range(s))
             if all(((p[i]>>j)^(p[pi[i]]>>pi[j]))&1==0 for i,j in pair)]
        seen=set()
        for code in range(1<<len(pair)):
            if code&force!=force or code in seen or 2*code.bit_count()>6*s-23+d:continue
            b=graph(s,code)
            if max(v.bit_count() for v in b)>4:continue
            seen.update(sum(1<<pi[k] for k in bits(code)) for pi in aut)
            if next(paths(seed(p,b)),None) is None:out.append((p,code))
    return sorted(out,key=lambda x:(-sum(v.bit_count() for v in x[0]),
                                    -x[1].bit_count(),x[1]))

# For an independent maximum-edge transversal, every choice gives
# independent marks. For fixed B-mask M of a shared vertex or unselected
# leaf, compute all MAXIMAL subcubes of legal private incidences. A fixed
# 1 in a cube means complete to that entire private group, a fixed 0
# anticomplete; the free coordinates may split arbitrarily. This is exact
# simultaneously over every private transversal, with no marked exceptions.
@lru_cache(None)
def cubes(b,y):
    s=len(b);h=2*s;S=(1<<s)-1;g=seed((0,)*s,b)
    F=(1<<(1<<h))-1
    pos=tuple(F//((1<<(1<<i))+1)<<(1<<i) for i in range(h))+(F if y else 0,)
    valid=F
    for I in combinations(range(h+1),5):
        X=sum(1<<i for i in I)
        deg=[(g[i]&X).bit_count() for i in I]
        if sum(deg) not in (6,8) or max(deg)>2:continue
        ends=[]
        while X:
            C=component(g,X);X^=C
            A=[i for i in bits(C) if (g[i]&C).bit_count()<=1]
            if len(A)!=(1 if C.bit_count()==1 else 2):break
            ends.append(A)
        else:
            if len(ends) in (1,2):
                for J in product(*ends):
                    z=valid
                    for i in I:z&=pos[i] if i in J else ~pos[i]
                    valid^=z
    ts=sorted(product(range(3),repeat=s),key=lambda a:-a.count(2))
    raw=[]
    for a in ts:
        one=sum(1<<i for i,v in enumerate(a) if v==1)
        zero=sum(1<<i for i,v in enumerate(a) if v==0)
        mask=sum(1<<q for q in range(1<<s) if not (one&~q or zero&q))
        raw.append((one,zero,mask))
    result=[]
    for M in range(1<<s):
        if not y and M.bit_count()<2:continue
        ok=(valid>>((1<<s)*M))&((1<<(1<<s))-1)
        kept=[]
        for A,D,V in raw:
            if V&~ok or any(not (a&~A or d&~D) for a,d in kept):continue
            kept.append((A,D))
        result.extend((M,A,D) for A,D in kept)
    return result

class CN:
    def __init__(self):
        self.pool=IDPool();self.sol=Solver(name="cadical195")
        self.t=self.var();self.sol.add_clause([self.t]);self.C={}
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
        if L not in self.C:
            x=self.var();self.C[L]=x
            for v in L:self.add([-x,v])
            self.add([x,*(-v for v in L)])
        return self.C[L]
    def bound(self,L,k):
        k-=L.count(self.t);L=[v for v in L if abs(v)!=self.t]
        if k<0:self.add([]);return
        if k>=len(L):return
        if k==0:
            for v in L:self.add([-v])
        else:
            for c in CardEnc.atmost(L,k,vpool=self.pool).clauses:self.add(c)
    def lex(self,A,B):
        eq=self.t
        for u,v in zip(A,B):
            if u!=v:
                self.add([-eq,u,-v])
                eq=self.conj([eq,-self.conj([u,-v]),-self.conj([-u,v])])

def kernel(G):
    n=len(G);F=(1<<n)-1;H=[v|1<<i for i,v in enumerate(G)]
    A=[list(bits(m)) for m in H]
    T=np.full((n,n,n),F,np.uint32)
    for j in range(3):
        shp=[1]*3;shp[j]=n
        T&=np.array([F^v for v in H],np.uint32).reshape(shp)
    tabs=[]
    for i in range(0,n,8):
        a=[0]*256
        for m in range(1,256):
            v=i+(m&-m).bit_length()-1
            a[m]=a[m&(m-1)]|(H[v] if v<n else 0)
        tabs.append(np.array(a,np.uint32))
    while T.all():
        U=np.zeros_like(T)
        for j,a in enumerate(tabs):U|=a[(T>>(8*j))&255]
        for ax in range(3):
            V=np.moveaxis(U,ax,0)
            U=np.moveaxis(np.stack([np.bitwise_and.reduce(V[a],axis=0) for a in A]),0,ax)
        U&=T
        if np.array_equal(U,T):return T
        T=U
    return None

def sizes(d,b):
    s=len(b);R=23-d
    aut=[pi for pi in permutations(range(s)) if all(
        ((b[i]>>j)^(b[pi[i]]>>pi[j]))&1==0 for i,j in combinations(range(s),2))]
    out=[]
    for a in product(*(range(1,7-v.bit_count()) for v in b)):
        m=R-sum(a)
        if not 0<=m<=sum(6-v.bit_count() for v in b)-R:continue
        if any(n+m<2 for n in a):continue
        if any(tuple(a[i] for i in pi)<a for pi in aut):continue
        out.append(a)
    return out

def solve(d,b,a,secs):
    s=len(b);S=(1<<s)-1
    l=list(range(1,s+1));groups=[];j=s+1
    for n in a:groups.append(list(range(j,j+n)));j+=n
    P=sum(groups,[]);own={v:i for i,I in enumerate(groups) for v in I}
    Y=list(range(24-(d-s),24));X=list(range(j,24-len(Y)));Z=X+Y;R=P+X
    slots=[6-b[i].bit_count()-a[i] for i in range(s)]
    allowed=[]
    # Bound possible escapes before SAT. For p private to i a neighbor
    # outside N[b_i] is compulsory. In a given cube a column missing b_i
    # can supply only as many such neighbors as its degree still allows.
    canescape=[0]*s;cansplit=[False]*s
    for y,vs in [(0,X),(1,Y)]:
        keep=[];maxesc=[0]*s
        if vs:
            for M,A,D in cubes(b,y):
                if any(slots[i]<1 for i in bits(M)):continue
                if M.bit_count()>sum(slots)-2*(len(X)-(not y)):continue
                fixed=sum(a[i] for i in bits(A))
                spare=7-y-M.bit_count()-fixed
                if spare<0:continue
                keep.append((M,A,D))
                for i in range(s):
                    if not ((M|D)>>i&1):
                        maxesc[i]=max(maxesc[i],a[i] if A>>i&1 else min(a[i],spare))
                    if not ((A|D)>>i&1) and spare:cansplit[i]=True
            if not keep:return "domain",0
        allowed.append(keep)
        for i in range(s):canescape[i]+=len(vs)*maxesc[i]
    if any(canescape[i]<a[i] or (a[i]>1 and not cansplit[i]) for i in range(s)):
        return "escape/split",0
    f=CN();t=f.t;E=[[-t]*24 for _ in range(24)]
    try:
        for i,j in combinations(range(24),2):
            if i==0:w=t if j in l+Y else -t
            elif i in l and j in l:w=t if b[i-1]>>(j-1)&1 else -t
            elif i in l and j in P:w=t if own[j]==i-1 else -t
            elif i in P and j in P and own[i]!=own[j]:w=-t
            else:w=f.var()
            E[i][j]=E[j][i]=w
        for v in range(24):f.bound(E[v],7)
        split=[[] for _ in a]
        for vs,dom in zip((X,Y),allowed):
            for z in vs:
                yes=[f.conj([E[z][v] for v in I]) for I in groups]
                no=[f.conj([-E[z][v] for v in I]) for I in groups]
                for i in range(s):split[i].append(f.conj([-yes[i],-no[i]]))
                f.add([f.conj([E[z][w] if M>>i&1 else -E[z][w] for i,w in enumerate(l)]+
                              [yes[i] for i in bits(A)]+[no[i] for i in bits(D)])
                       for M,A,D in dom])
            for u,v in zip(vs,vs[1:]):f.lex([E[u][w] for w in l+P],[E[v][w] for w in l+P])
        for i,I in enumerate(groups):
            if a[i]>1:f.add(split[i])
            for v in I:f.add([f.conj([E[v][z],-E[l[i]][z]]) for z in Z])
            for u,v in zip(I,I[1:]):f.lex([E[u][w] for w in Z],[E[v][w] for w in Z])
        for L in combinations(l+Y,s-1):
            f.add([f.conj([-E[u][v] for u in L]) for v in R])
        f.sol.conf_budget(500)
        if f.sol.solve_limited() is False:return "column-UNSAT",0
        for u in range(24):
            for v in range(24):
                if u!=v:f.add([f.conj([E[u][w],-E[v][w]]) for w in range(24) if w not in (u,v)])
        end=monotonic()+secs;F=(1<<24)-1;models=0
        while monotonic()<end:
            f.sol.conf_budget(250)
            sat=f.sol.solve_limited()
            if sat is None:continue
            if not sat:return "completion-UNSAT",models
            pos=set(f.sol.get_model());models+=1
            G=[sum(1<<j for j,v in enumerate(L) if v in pos) for L in E]
            cls=set()
            for q in paths(G):
                cls.add(frozenset(w for i,j in combinations(range(6),2)
                    for w in [(-1 if j==i+1 else 1)*E[q[i]][q[j]]] if w!=-t))
            if cls:
                for c in sorted(cls,key=lambda a:(len(a),tuple(sorted(a))))[:700]:f.add(c)
                continue
            # Minimum-order modular obstruction. Compute the least module
            # containing each pair by repeatedly adjoining all splitters.
            mods=set()
            for u,v in combinations(range(24),2):
                D=(1<<u)|(1<<v)
                while True:
                    m=sum(1<<w for w in bits(F^D) if 0<(G[w]&D)<D)
                    if not m:break
                    D|=m
                if D!=F:mods.add(D)
            if mods:
                for D in mods:
                    f.add([f.conj([-f.conj([E[w][v] for v in bits(D)]),
                                   -f.conj([-E[w][v] for v in bits(D)])]) for w in bits(F^D)])
                continue
            T=kernel(G)
            if T is not None:
                print("COUNTEREXAMPLE",G,"P6 count",sum(1 for _ in paths(G)),
                      "three-cop kernel lex multiset masks",
                      [int(T[c]) for c in combinations_with_replacement(range(24),3)],flush=True)
                return "EVADES",models
            f.add([(-1 if G[i]>>j&1 else 1)*E[i][j] for i,j in combinations(range(24),2)
                   if abs(E[i][j])!=t])
        return "TIME",models
    finally:f.sol.delete()

prev={(5,4):[10,11,12,13],(6,4):[9,10,11,12,13],(7,4):[21,22,23,24],
      (6,5):[23,25,27,28,29,30,31],(7,5):list(range(42,52))}
end=monotonic()+261
jobs=[]
for (d,s),indices in prev.items():
    root=roots(d,s)
    ls=[(i,root[i][0],root[i][1]) for i in indices]
    print("unresolved index/core/code mapping",d,s,ls,flush=True)
    for i,p,code in ls:
        if not any(p) and not (s==4 and code==0):
            jobs.append((d,s,i,code))
for d,s,i,code in jobs:
    if monotonic()>end:break
    b=graph(s,code);L=sizes(d,b);cnt=Counter();unfinished=[];models=0
    for j,a in enumerate(L):
        if monotonic()>end:break
        st,m=solve(d,b,a,min(1.4,max(.05,end-monotonic())))
        models+=m;cnt[st]+=1
        if st in ("TIME","EVADES"):unfinished.append(j)
        if st=="EVADES":break
    print("cap7 d,s,index,code",(d,s,i,code),"private size cells",len(L),
          "outcomes",dict(cnt),"models",models,"unstarted",len(L)-sum(cnt.values()),
          "timed/open size indices",unfinished,flush=True)
    if cnt["EVADES"]:break
```
