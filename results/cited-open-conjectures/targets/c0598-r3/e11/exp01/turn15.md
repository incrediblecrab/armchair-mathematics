```python
from itertools import combinations, permutations, product
from functools import lru_cache
from collections import Counter
from time import monotonic
import networkx as nx
import numpy as np
from pysat.solvers import Solver
from pysat.card import CardEnc
from pysat.formula import IDPool

def bits(m):
    while m:
        q=m&-m
        yield q.bit_length()-1
        m^=q

def comp(g,S):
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

def columns(g,at_h):
    # All possible incidences of an outsider with P+B; adjacency to h fixed.
    n=len(g)-1
    F=(1<<(1<<n))-1
    pos=tuple(F//((1<<(1<<i))+1)<<(1<<i) for i in range(n))+(F if at_h else 0,)
    for I in combinations(range(n+1),5):
        S=sum(1<<v for v in I)
        deg=[(g[v]&S).bit_count() for v in I]
        if sum(deg) not in (6,8) or max(deg)>2:continue
        end=[]
        while S:
            C=comp(g,S);S^=C
            A=[i for i in bits(C) if (g[i]&C).bit_count()<=1]
            if len(A)!=(1 if C.bit_count()==1 else 2):break
            end.append(A)
        else:
            if len(end)==1:choices=((i,) for i in end[0])
            elif len(end)==2:choices=product(*end)
            else:continue
            for J in choices:
                z=F
                for i in I:z&=pos[i] if i in J else ~pos[i]
                F^=z
    return F

def game(G,k):
    n=len(G);H=[m|1<<i for i,m in enumerate(G)]
    A=[list(bits(m)) for m in H]
    T=np.full((n,)*k,(1<<n)-1,np.uint32)
    for ax in range(k):
        shp=[1]*k;shp[ax]=n
        T&=np.array([((1<<n)-1)^m for m in H],np.uint32).reshape(shp)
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

class SAT:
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
    def bound(self,L,k,guard=None):
        k-=L.count(self.t)
        L=[v for v in L if abs(v)!=self.t]
        tail=[] if guard is None else [-guard]
        if k<0:self.add(tail);return
        if k>=len(L):return
        if k==0:
            for v in L:self.add([-v]+tail)
        else:
            for c in CardEnc.atmost(L,k,vpool=self.pool).clauses:self.add(c+tail)
    def lex(self,A,B):
        eq=self.t
        for u,v in zip(A,B):
            if u!=v:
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

def graph(code,s):
    b=[0]*s
    for k,(i,j) in enumerate(combinations(range(s),2)):
        if code>>k&1:b[i]|=1<<j;b[j]|=1<<i
    return tuple(b)

# Enumerate cores via sorted rooted forests (complements of trivially
# perfect graphs), and leaf graphs up to automorphisms preserving p.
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

@lru_cache(None)
def roots(cap,d,s):
    out=[];pair=list(combinations(range(s),2));m=len(pair)
    for forest in forests(s):
        p=core(forest)
        if any(x.bit_count()>=cap for x in p):continue
        force=sum(1<<k for k,(i,j) in enumerate(pair)
                  if not (p[i]>>j&1) and p[i]!=p[j])
        if 2*force.bit_count()>s*(cap-1)-(23-d):continue
        aut=[tuple(pair.index(tuple(sorted((pi[i],pi[j])))) for i,j in pair)
             for pi in permutations(range(s))
             if all(((p[i]>>j)^(p[pi[i]]>>pi[j]))&1==0 for i,j in pair)]
        seen=set()
        for code in range(1<<m):
            if code&force!=force or code in seen:continue
            if 2*code.bit_count()>s*(cap-1)-(23-d):continue
            b=graph(code,s)
            if max(v.bit_count() for v in b)>cap-3:continue
            seen.update(sum(1<<pi[k] for k in bits(code)) for pi in aut)
            if next(paths(seed(p,b),6),None) is None:out.append((p,code))
    return sorted(out,key=lambda x:(-sum(v.bit_count() for v in x[0]),
                                    -x[1].bit_count(),x[1]))

def solve(cap,d,p,code,seconds):
    s=len(p);h=2*s;P=list(range(s));B=list(range(s,h));b=graph(code,s)
    X=list(range(h+1,h+1+23-d-s));Y=list(range(h+1+len(X),24))
    R=P+X;g=seed(p,b);S=(1<<s)-1
    # Maximum-edge representative transversal. Its private replacements
    # include simultaneous substitutions; these will be checked on models.
    column=[]
    for around,vs in [(False,X),(True,Y)]:
        rows=[]
        if vs:
            for v in bits(columns(g,around)):
                M=v>>s;Q=v&S
                if v.bit_count()+int(around)>cap:continue
                if not around and (not M or (M.bit_count()==1 and
                    (Q&~M).bit_count()>p[(M&-M).bit_length()-1].bit_count())):continue
                rows.append(v)
        column.append(rows)
    # Sound early fold obstruction, allowing EACH unselected neighbor of
    # h to distinguish marked vertices from one another.
    possibles=[v for v in column[0]]+[v|1<<h for v in column[1]]
    for i in range(h+1):
        for j in range(h+1):
            if i!=j and not g[i]&~(g[j]|1<<j):
                if not any(v>>i&1 and not v>>j&1 for v in possibles):
                    return "NO-COLUMN",{}
    f=SAT();t=f.t;E=[[-t]*24 for _ in range(24)]
    try:
        for i,j in combinations(range(24),2):
            if j<=h:v=t if g[i]>>j&1 else -t
            elif i==h:v=t if j in Y else -t
            else:v=f.var()
            E[i][j]=E[j][i]=v
        for L in E:f.bound(L,cap)
        for vs,rows in zip((X,Y),column):
            for z in vs:f.table(E[z][:h],rows)
            for a,b1 in zip(vs,vs[1:]):f.lex(E[a][:h],E[b1][:h])
        for i,j in combinations(P,2):
            if (p[i]^p[j]|b[i]^b[j])&~((1<<i)|(1<<j)):continue
            f.lex([E[v][z] for v in (i,s+i) for z in X+Y],
                  [E[v][z] for v in (j,s+j) for z in X+Y])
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
        for u in B:
            f.add([f.conj([E[u][z],E[u][w],-E[z][w]]) for z,w in combinations(R,2)])
        # MINIMUM cover means no subset of s-1 leaves among ALL d covers R.
        for subset in combinations(B+Y,s-1):
            f.add([f.conj([-E[v][z] for v in subset]) for z in R])
        holes=[]
        # h parked, each x needs a nonchordal component in R-N[x].
        for x in R+B+Y:
            D={z:f.var() for z in R if x!=z and E[x][z]!=t}
            holes.append(D)
            f.bound([-v for v in D.values()],len(D)-4);f.bound(list(D.values()),6)
            for z,v in D.items():
                f.add([-v,-E[x][z]])
                L=[f.conj([D[w],E[z][w]]) for w in D if z!=w]
                f.bound(L,2,v);f.bound([-u for u in L],len(L)-2,v)
        end=monotonic()+seconds;stats=Counter();full=(1<<24)-1
        while monotonic()<end:
            f.sol.conf_budget(500)
            ok=f.sol.solve_limited()
            if ok is None:continue
            if not ok:return "UNSAT",dict(stats)
            pos=set(f.sol.get_model())
            G=[sum(1<<j for j,v in enumerate(a) if v in pos) for a in E]
            stats['models']+=1;changed=False
            for D in holes:
                W=[z for z,v in D.items() if v in pos]
                for i,j,k in combinations(W,3):
                    if G[i]>>j&1 and G[i]>>k&1 and G[j]>>k&1:
                        f.add([-D[i],-D[j],-D[k],-E[i][j],-E[i][k],-E[j][k]])
                        changed=True
            private=[[i]+[z for z in X if pr[z,i] in pos] for i in P]
            ma=sum(x.bit_count() for x in p)//2
            for A in product(*private):
                edges=[E[u][v] for u,v in combinations(A,2) if G[u]>>v&1]
                if len(edges)>ma:
                    f.add([-pr[z,i] for i,z in enumerate(A) if z in X]+
                          [-w for w in edges[:ma+1]])
                    changed=True
            for x in range(24):
                rem=full&~(G[x]|1<<x)
                while rem:
                    K=comp(G,rem);rem^=K
                    if K.bit_count()>=10:continue
                    f.add([E[x][u] for u in bits(K)]+[
                        f.conj([-E[x][v],-f.conj([-E[u][v] for u in bits(K)])])
                        for v in range(24) if v!=x and not (K>>v&1)])
                    stats['small-component']+=1;changed=True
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
            cops,T=game(G,3)
            if not cops:
                from itertools import combinations_with_replacement
                print("COUNTEREXAMPLE",G,"P5/P6 sets",
                      *[sum(1 for _ in paths(G,k)) for k in (5,6)],
                      "cop multisets lex evasion masks",
                      [int(T[c]) for c in combinations_with_replacement(range(24),3)],flush=True)
                return "EVADES",dict(stats)
            f.add([(-1 if G[i]>>j&1 else 1)*E[i][j] for i,j in combinations(range(24),2)
                   if abs(E[i][j])!=t])
        return "TIME",dict(stats)
    finally:
        f.sol.delete()

cells=[(7,4,4),(7,5,5),(7,5,4),(7,6,5),(7,6,4),(7,7,5),(7,7,4)]
end=monotonic()+261
for cell in cells:
    cap,d,s=cell;L=roots(*cell);status=Counter();unfinished=[];cnt=Counter()
    print("starting cell",cell,"paired orbits",len(L),flush=True)
    for i,(p,b) in enumerate(L):
        if monotonic()>end:
            unfinished.extend((j,"unstarted") for j in range(i,len(L)))
            break
        out,c=solve(cap,d,p,b,min(3.5,max(.1,end-monotonic())))
        status[out]+=1;cnt.update(c)
        if out not in ("UNSAT","NO-COLUMN"):
            unfinished.append((i,out))
        if out=="EVADES":break
    print("cell",cell,"statuses",dict(status),"model counts",dict(cnt),
          "unresolved orbit indices",unfinished,flush=True)
    if monotonic()>end or status["EVADES"]:break
```
