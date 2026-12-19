```python
from itertools import combinations, combinations_with_replacement, permutations, product
from functools import lru_cache
from collections import Counter
from time import monotonic
from pysat.solvers import Solver
from pysat.formula import IDPool
from pysat.card import CardEnc
import numpy as np

# Split the remaining d=s=4,5 roots by the sizes of ALL private groups.
# Under the maximum-edge marking, an empty marked core implies that
# different private groups are anticomplete. The only remaining (7,4,4)
# root has empty B; for (7,5,5) test empty B and one edge explicitly.
# Also try d=5,s=4, permitting ALL edges at the unselected leaf.
#
# Additional minimum-order condition: no proper nontrivial module D.
# Keep one d in D; project the robber in D to d. On a projected capture
# at d one cop guards EVERY exit, while another walks to a common outside
# neighbor, which dominates D. In particular each nonsingleton private
# group must be split by some outsider other than a selected leaf.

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

def graph(s,code):
    b=[0]*s
    for k,(i,j) in enumerate(combinations(range(s),2)):
        if code>>k&1:b[i]|=1<<j;b[j]|=1<<i
    return tuple(b)

@lru_cache(None)
def rules(B,y):
    s=len(B);S=(1<<s)-1;h=2*s
    g=tuple(1<<(s+i) for i in range(s))+tuple(
        1<<i|z<<s|1<<h for i,z in enumerate(B))+(S<<s,)
    full=(1<<(1<<h))-1
    pos=tuple(full//((1<<(1<<i))+1)<<(1<<i) for i in range(h))+(full if y else 0,)
    valid=full
    for I in combinations(range(h+1),5):
        X=sum(1<<i for i in I)
        deg=[(g[i]&X).bit_count() for i in I]
        if sum(deg) not in (6,8) or max(deg)>2:continue
        end=[]
        while X:
            C=component(g,X);X^=C
            A=[i for i in bits(C) if (g[i]&C).bit_count()<=1]
            if len(A)!=(1 if C.bit_count()==1 else 2):break
            end.append(A)
        else:
            if len(end) not in (1,2):continue
            for J in product(*end):
                z=valid
                for i in I:z&=pos[i] if i in J else ~pos[i]
                valid^=z
    # For each B-mask M, prime forbidden cubes of representative incidences.
    cubes=sorted(((a,b) for a in range(S+1) for b in range(S+1) if not a&b),
                 key=lambda ab:(ab[0]|ab[1]).bit_count())
    result={}
    for M in range(S+1):
        if not y and M.bit_count()<2:continue
        ok=list(bits((valid>>((S+1)*M))&((1<<(S+1))-1)))
        bad=[]
        for a,b in cubes:
            if any(A&~a==0 and D&~b==0 for A,D in bad):continue
            if not any(not (a&~p or b&p) for p in ok):bad.append((a,b))
        result[M]=bad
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
        for a,b in zip(A,B):
            if a!=b:
                self.add([-eq,a,-b])
                eq=self.conj([eq,-self.conj([a,-b]),-self.conj([-a,b])])

def kernel(G,k):
    n=len(G);F=(1<<n)-1;H=[v|1<<i for i,v in enumerate(G)]
    A=[list(bits(m)) for m in H]
    T=np.full((n,)*k,F,np.uint32)
    for j in range(k):
        shp=[1]*k;shp[j]=n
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
        for ax in range(k):
            V=np.moveaxis(U,ax,0)
            U=np.moveaxis(np.stack([np.bitwise_and.reduce(V[a],axis=0) for a in A]),0,ax)
        U&=T
        if np.array_equal(U,T):return T
        T=U
    return None

def solve(d,B,nvec,maxtime):
    s=len(B);f=CN();t=f.t
    h=0;leaf=list(range(1,s+1));i0=s+1;groups=[]
    for n in nvec:
        groups.append(list(range(i0,i0+n)));i0+=n
    P=sum(groups,[]);own={v:i for i,I in enumerate(groups) for v in I}
    Y=list(range(24-(d-s),24));X=list(range(i0,24-len(Y)));Z=X+Y;R=P+X
    E=[[-t]*24 for _ in range(24)]
    try:
        for i,j in combinations(range(24),2):
            if i==h:v=t if j in leaf+Y else -t
            elif i in leaf and j in leaf:v=t if B[i-1]>>(j-1)&1 else -t
            elif i in leaf and j in P:v=t if i-1==own[j] else -t
            elif i in P and j in P and own[i]!=own[j]:v=-t
            else:v=f.var()
            E[i][j]=E[j][i]=v
        for u in range(24):f.bound(E[u],7)
        split=[[] for I in groups]
        for z in Z:
            HA=[];HZ=[]
            for i,I in enumerate(groups):
                HA.append(-f.conj([-E[z][v] for v in I]))
                HZ.append(-f.conj([E[z][v] for v in I]))
                split[i].append(f.conj([HA[-1],HZ[-1]]))
            table=rules(B,z in Y)
            fac=[]
            for M,bad in table.items():
                gate=f.conj([E[z][v] if M>>i&1 else -E[z][v] for i,v in enumerate(leaf)])
                fac.append(gate)
                for a,b in bad:f.add([-gate]+[-HA[i] for i in bits(a)]+[-HZ[i] for i in bits(b)])
            f.add(fac)
        for i,I in enumerate(groups):
            if len(I)>1:f.add(split[i])
            for v in I:
                f.add([f.conj([E[z][v],-E[z][1+i]]) for z in Z])
            for u,v in zip(I,I[1:]):f.lex([E[z][u] for z in Z],[E[z][v] for z in Z])
        for vs in [X,Y]:
            for u,v in zip(vs,vs[1:]):f.lex([E[u][w] for w in leaf+P],[E[v][w] for w in leaf+P])
        for ss in combinations(leaf+Y,s-1):
            f.add([f.conj([-E[u][v] for u in ss]) for v in R])
        # First SAT call uses just the one-column and incidence constraints.
        f.sol.conf_budget(1000)
        if f.sol.solve_limited() is False:return "column-UNSAT",0
        for u in range(24):
            for v in range(24):
                if u!=v:f.add([f.conj([E[u][w],-E[v][w]])
                                for w in range(24) if w not in (u,v)])
        for x in R+leaf+Y:
            # Four safe vertices are necessary for a nonchordal component.
            f.bound([E[x][z] for z in R if z!=x],len(R)-(x in R)-4)
        stats=0;end=monotonic()+maxtime;full=(1<<24)-1
        while monotonic()<end:
            f.sol.conf_budget(250)
            sat=f.sol.solve_limited()
            if sat is None:continue
            if not sat:return "completion-UNSAT",stats
            pos=set(f.sol.get_model());stats+=1
            G=[sum(1<<j for j,v in enumerate(L) if v in pos) for L in E]
            cls=set()
            for a in paths(G,6):
                cls.add(frozenset(w for i,j in combinations(range(6),2)
                    for w in [(-1 if j==i+1 else 1)*E[a[i]][a[j]]] if w!=-t))
            if cls:
                # Every path on every representative choice is included.
                for c in sorted(cls,key=lambda a:(len(a),tuple(sorted(a))))[:700]:f.add(c)
                continue
            T=kernel(G,3)
            if T is not None:
                print("COUNTEREXAMPLE",G,"P5/P6",*[sum(1 for _ in paths(G,k)) for k in (5,6)],
                      "three-cop kernel lex multiset masks",
                      [int(T[c]) for c in combinations_with_replacement(range(24),3)],flush=True)
                return "EVADES",stats
            f.add([(-1 if G[i]>>j&1 else 1)*E[i][j] for i,j in combinations(range(24),2)
                   if abs(E[i][j])!=t])
        return "TIME",stats
    finally:f.sol.delete()

def sizecells(d,B):
    s=len(B);R=23-d
    aut=[pi for pi in permutations(range(s))
         if all(((B[i]>>j)^(B[pi[i]]>>pi[j]))&1==0 for i,j in combinations(range(s),2))]
    out=[]
    for a in product(*(range(1,7-v.bit_count()) for v in B)):
        m=R-sum(a)
        if not 0<=m<=sum(6-v.bit_count() for v in B)-R:continue
        if any(tuple(a[i] for i in pi)<a for pi in aut):continue
        if any(n+m<2 for n in a):continue
        out.append(a)
    return sorted(out,key=lambda a:(R-sum(a),a))

end=monotonic()+262
for d,s,code in [(4,4,0),(5,5,0),(5,5,1),(5,4,0),(6,4,0),(7,4,0)]:
    B=graph(s,code);L=sizecells(d,B);cnt=Counter();unfinished=[];models=0
    print("root (cap,d,s; independent P,B-code)",(7,d,s,code),
          "private size cells",len(L),flush=True)
    for j,a in enumerate(L):
        if monotonic()>end:break
        st,m=solve(d,B,a,min(1.4,max(.05,end-monotonic())))
        models+=m;cnt[st]+=1
        if st in ("TIME","EVADES"):unfinished.append((j,a))
        if st=="EVADES":break
    print("processed",dict(cnt),"models",models,"unstarted",len(L)-sum(cnt.values()),
          "first 20 timed/open size cells",unfinished[:20],flush=True)
    if monotonic()>end or cnt["EVADES"]:break
```
