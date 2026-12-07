```python
from itertools import combinations, combinations_with_replacement, product
from functools import lru_cache
from collections import Counter
from time import monotonic
import numpy as np
from pysat.solvers import Solver
from pysat.formula import IDPool
from pysat.card import CardEnc

# Last six roots at (Delta,d,s)=(7,7,6). Keep a cop on h at all times
# WITHOUT requiring it to be the same cop. If the second cop occupies a
# neighbor a of h, then (h,a)->(b,h) is legal for EVERY b in N(h).
# Thus the third cop can make an unrestricted move while the other two
# forbid any chosen leaf's entire row on the very same turn.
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

def leafgraph(code):
    b=[0]*6
    for k,(i,j) in enumerate(combinations(range(6),2)):
        if code>>k&1:b[i]|=1<<j;b[j]|=1<<i
    return b

def allowed_cubes(b):
    # Complete 6-dimensional boxes of representative incidences. Every
    # vertex may take every available representative in each private group.
    g=tuple(1<<(6+i) for i in range(6))+tuple(
        1<<i | z<<6 | 1<<12 for i,z in enumerate(b))+(63<<6,)
    F=(1<<4096)-1
    pos=tuple(F//((1<<(1<<i))+1)<<(1<<i) for i in range(12))
    valid=[F,F]
    for I in combinations(range(13),5):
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
                z=F
                for i in I:
                    if i!=12:z &= pos[i] if i in J else ~pos[i]
                for y in ((int(12 in J),) if 12 in I else (0,1)):
                    valid[y]&=~z
    raw=[]
    for a in sorted(product(range(3),repeat=6),key=lambda a:-a.count(2)):
        A=sum(1<<i for i,v in enumerate(a) if v==1)
        D=sum(1<<i for i,v in enumerate(a) if v==0)
        V=sum(1<<q for q in range(64) if not(A&~q or D&q))
        raw.append((A,D,V))
    out=[{},{}]
    for y in (0,1):
        for m in range(64):
            if not y and m.bit_count()<2:continue
            good=(valid[y]>>(64*m))&((1<<64)-1)
            kept=[]
            for A,D,V in raw:
                if V&~good or any(not(a&~A or d&~D) for a,d in kept):continue
                kept.append((A,D))
            out[y][m]=kept
    return out

class Formula:
    def __init__(self):
        self.pool=IDPool();self.s=Solver(name="cadical195")
        self.t=self.var();self.s.add_clause([self.t]);self.C={}
    def var(self):return self.pool.id()
    def add(self,L):
        L=frozenset(L)
        if self.t in L or any(-v in L for v in L):return
        self.s.add_clause(sorted(L-{-self.t},key=abs))
    def conj(self,L):
        L=frozenset(v for v in L if v!=self.t)
        if -self.t in L or any(-v in L for v in L):return -self.t
        if not L:return self.t
        if len(L)==1:return next(iter(L))
        if L not in self.C:
            x=self.var();self.C[L]=x
            for v in L:self.s.add_clause([-x,v])
            self.s.add_clause([x,*(-v for v in L)])
        return self.C[L]
    def bound(self,L,k):
        k-=L.count(self.t);L=[v for v in L if abs(v)!=self.t]
        if k<0:self.add([]);return
        if k>=len(L):return
        if k==0:
            for v in L:self.add([-v])
        else:
            for q in CardEnc.atmost(L,k,vpool=self.pool).clauses:self.s.add_clause(q)
    def lex(self,A,B):
        eq=self.t
        for u,v in zip(A,B):
            if u!=v:
                self.add([-eq,u,-v])
                eq=self.conj([eq,-self.conj([u,-v]),-self.conj([-u,v])])

def game(G):
    n=len(G);F=(1<<n)-1;H=[v|1<<i for i,v in enumerate(G)]
    A=[list(bits(m)) for m in H];T=np.full((n,n,n),F,np.uint32)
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

def job(code,end):
    b=leafgraph(code);P=list(range(6));B=list(range(6,12));h=12
    X=list(range(13,23));y=23;Z=X+[y];R=P+X;D=B+[y]
    f=Formula();t=f.t;E=[[-t]*24 for _ in range(24)]
    try:
        for i,j in combinations(range(24),2):
            if i==h or j==h:v=t if (j if i==h else i) in D else -t
            elif i in P and j in P:v=-t
            elif i in P and j in B:v=t if j==i+6 else -t
            elif i in B and j in B:v=t if (b[i-6]>>(j-6))&1 else -t
            else:v=f.var()
            E[i][j]=E[j][i]=v
        for a in E:f.bound(a,7)
        M={(z,m):f.conj([E[z][v] if m>>i&1 else -E[z][v] for i,v in enumerate(B)])
           for z in Z for m in range(64)}
        pr={(z,i):M[z,1<<i] for z in X for i in P}
        sh={z:f.conj([-pr[z,i] for i in P]) for z in X}
        for z in X:
            f.add([E[z][v] for v in B])
            for i in P:
                for j in P:
                    if i!=j:f.add([-pr[z,i],-E[z][j]])
        for z,w in combinations(X,2):
            for i in P:
                for j in P:
                    if i!=j:f.add([-pr[z,i],-pr[w,j],-E[z][w]])
        tbl=allowed_cubes(b)
        split=[[] for i in P]
        for z in Z:
            yes=[];no=[]
            for i in P:
                hit=-f.conj([-E[z][i]]+[-f.conj([pr[w,i],E[z][w]]) for w in X if w!=z])
                miss=-f.conj([E[z][i]]+[-f.conj([pr[w,i],-E[z][w]]) for w in X if w!=z])
                yes.append(-miss);no.append(-hit)
                split[i].append(f.conj([hit,miss,sh[z] if z in X else t]))
            for m,cs in tbl[int(z==y)].items():
                f.add([-M[z,m]]+[f.conj([yes[i] for i in bits(A)]+[no[i] for i in bits(N)])
                                   for A,N in cs])
        for i in P:
            for z in X:f.add([-pr[z,i]]+split[i])
        for u,v in zip(X,X[1:]):
            f.lex([sh[u]]+[E[u][w] for w in B+P],[sh[v]]+[E[v][w] for w in B+P])
        for i,j in combinations(P,2):
            if (b[i]^b[j])&~((1<<i)|(1<<j)):continue
            f.lex([E[v][w] for v in (6+i,i) for w in Z],
                  [E[v][w] for v in (6+j,j) for w in Z])
        for ss in combinations(D,5):
            f.add([f.conj([-E[u][r] for u in ss]) for r in R])
        for v in B:
            f.add([f.conj([E[v][u],E[v][w],-E[u][w]]) for u,w in combinations(R,2)])
        for u in range(24):
            for v in range(24):
                if u!=v:f.add([f.conj([E[u][w],-E[v][w]]) for w in range(24) if w not in (u,v)])

        def assumptions(m):
            return ([sh[X[m-1]]] if m else [])+([-sh[X[m]]] if m<10 else [])
        live=[];out={};stats=Counter()
        for m in range(11):
            f.s.conf_budget(500)
            if f.s.solve_limited(assumptions=assumptions(m)) is False:out[m]="incidence-UNSAT"
            else:live.append(m)
        if not live:return out,stats

        # K[x,r] is the projection, forgetting the mobile guard's leaf,
        # of an evasion relation. Every x->u, including a pass, requires
        # for EACH chosen leaf l some w in N_R[r] outside its row with
        # K[u,w]. An OPTIONAL roamer move is always guarded by E[x][u].
        K={(x,r):(-t if x==r or E[x][r]==t else f.var())
           for x in range(24) for r in R}
        for (x,r),k in K.items():f.add([-k,-E[x][r]])
        usable={(x,w,l):f.conj([K[x,w],-E[l][w]])
                for x in range(24) for w in R for l in D}
        for u in range(24):
            for l in D:f.add([usable[u,w,l] for w in R])
            for r in R:
                need=f.var()
                for x in range(24):
                    f.add([-K[x,r],need,-E[x][u] if x!=u else -t])
                for l in D:
                    f.add([-need]+[f.conj([usable[u,w,l],E[r][w] if w!=r else t]) for w in R])
        full=(1<<24)-1
        def handle_model():
            pos=set(f.s.get_model())
            G=[sum(1<<j for j,v in enumerate(a) if v in pos) for a in E]
            stats['models']+=1; changed=False
            clauses=set()
            for a in paths(G,6):
                clauses.add(frozenset(v for i,j in combinations(range(6),2)
                    for v in [(-1 if j==i+1 else 1)*E[a[i]][a[j]]] if v!=-t))
            if clauses:
                for c in sorted(clauses,key=lambda a:(len(a),tuple(sorted(a))))[:700]:f.add(c)
                changed=True;stats['path-models']+=1
            for x in range(24):
                rem=full&~(G[x]|1<<x)
                while rem:
                    C=component(G,rem);rem^=C
                    if C.bit_count()>=10:continue
                    f.add([E[x][u] for u in bits(C)]+[
                        f.conj([-E[x][v],-f.conj([-E[u][v] for u in bits(C)])])
                        for v in range(24) if v!=x and not (C>>v&1)])
                    changed=True
            if changed:return False
            T=game(G);stats['full-games']+=1
            if T is not None:
                def iscycle(V):
                    S=sum(1<<i for i in V)
                    return all((G[i]&S).bit_count()==2 for i in V) and component(G,S)==S
                print("COUNTEREXAMPLE adjacency",G,"P5/P6 sets",
                      *[sum(1 for _ in paths(G,k)) for k in (5,6)],
                      "C5",next((v for v in combinations(range(24),5) if iscycle(v)),None),
                      "three-cop kernel lex multiset masks",
                      [int(T[c]) for c in combinations_with_replacement(range(24),3)],flush=True)
                return True
            f.add([(-1 if G[i]>>j&1 else 1)*E[i][j] for i,j in combinations(range(24),2)
                   if abs(E[i][j])!=t])
            return False

        # Fair-share time slices, reusing every learned structural clause
        # between numbers of shared extras. No timeout counts as UNSAT.
        while live and monotonic()<end:
            for m in live[:]:
                if monotonic()>=end:break
                stop=min(end,monotonic()+max(.25,(end-monotonic())/(1+len(live))))
                while monotonic()<stop:
                    f.s.conf_budget(400)
                    v=f.s.solve_limited(assumptions=assumptions(m))
                    if v is False:
                        out[m]="switch/completion-UNSAT";live.remove(m);break
                    if v and handle_model():
                        out[m]="EVADES";return out,stats
        out.update((m,"TIME") for m in live)
        return out,stats
    finally:f.s.delete()

codes=[16897,24608,16896,24576,16384,0]
deadline=monotonic()+263
for k,code in enumerate(codes):
    now=monotonic()
    if now>=deadline:
        print("unstarted",codes[k:],flush=True);break
    out,stats=job(code,now+(deadline-now)/(len(codes)-k))
    print("(7,7,6) empty representative core; leaf code",code,
          "shared counts by status",
          {st:sorted(m for m,v in out.items() if v==st) for st in sorted(set(out.values()))},
          "models",dict(stats),flush=True)
    if "EVADES" in out.values():break
```
