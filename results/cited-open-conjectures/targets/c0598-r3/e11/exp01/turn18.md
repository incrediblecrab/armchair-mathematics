```python
from itertools import combinations, combinations_with_replacement, permutations, product
from functools import lru_cache
from collections import Counter
from time import monotonic
import numpy as np
from pysat.solvers import Solver
from pysat.card import CardEnc
from pysat.formula import IDPool

def bits(m):
    while m:
        b=m&-m
        yield b.bit_length()-1
        m^=b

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

def allroots(d,s):
    pair=list(combinations(range(s),2));m=len(pair)
    capedges=(6*s-(23-d))//2
    @lru_cache(None)
    def graph(code):
        a=[0]*s
        for k in bits(code):
            i,j=pair[k];a[i]|=1<<j;a[j]|=1<<i
        return tuple(a)
    trans=[(pi,[1<<pair.index(tuple(sorted((pi[i],pi[j])))) for i,j in pair])
           for pi in permutations(range(s))]
    out=[]
    for forest in forests(s):
        p=core(forest)
        if any(sorted((p[i]&sum(1<<u for u in I)).bit_count() for i in I)==[0,1,1,2]
               for I in combinations(range(s),4)):continue
        force=sum(1<<k for k,(i,j) in enumerate(pair)
                  if not (p[i]>>j&1) and p[i]!=p[j])
        if force.bit_count()>capedges:continue
        aut=[q for pi,q in trans if all(((p[i]>>j)^(p[pi[i]]>>pi[j]))&1==0 for i,j in pair)]
        seen=set();opt=((1<<m)-1)^force;z=opt
        while True:
            code=z|force
            if code not in seen and code.bit_count()<=capedges:
                b=graph(code)
                if max(v.bit_count() for v in b)<=4:
                    ids=list(bits(code))
                    seen.update(sum(q[k] for k in ids) for q in aut)
                    if next(paths(seed(p,b),6),None) is None:out.append((p,code,b))
            if not z:break
            z=(z-1)&opt
    return sorted(out,key=lambda x:(-sum(v.bit_count() for v in x[0]),-x[1].bit_count(),x[1]))

@lru_cache(None)
def tables(p,b):
    g=seed(p,b);s=len(p);h=2*s;S=(1<<s)-1
    F=(1<<(1<<h))-1
    pos=tuple(F//((1<<(1<<i))+1)<<(1<<i) for i in range(h))
    valid=[F,F]
    for I in combinations(range(h+1),5):
        X=sum(1<<i for i in I)
        deg=[(g[i]&X).bit_count() for i in I]
        if sum(deg) not in (6,8) or max(deg)>2:continue
        ends=[]
        while X:
            C=comp(g,X);X^=C
            A=[i for i in bits(C) if (g[i]&C).bit_count()<=1]
            if len(A)!=(1 if C.bit_count()==1 else 2):break
            ends.append(A)
        else:
            if len(ends) not in (1,2):continue
            for J in product(*ends):
                z=F
                for i in I:
                    if i!=h:z &= pos[i] if i in J else ~pos[i]
                for y in ((int(h in J),) if h in I else (0,1)):
                    valid[y]&=~z
    out=[]
    for y,V in enumerate(valid):
        L=[]
        for v in bits(V):
            M=v>>s;P=v&S
            if v.bit_count()+y>7:continue
            if not y and (not M or (M.bit_count()==1 and
                    (P&~M).bit_count()>p[(M&-M).bit_length()-1].bit_count())):continue
            L.append(v)
        out.append(tuple(L))
    return tuple(out)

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
    def bound(self,L,k,guard=None):
        k-=L.count(self.t);L=[v for v in L if abs(v)!=self.t]
        tail=[] if guard is None else [-guard]
        if k<0:self.add(tail);return
        if k>=len(L):return
        if not k:
            for v in L:self.add([-v]+tail)
        else:
            for c in CardEnc.atmost(L,k,vpool=self.pool).clauses:self.add(c+tail)
    def lex(self,A,B):
        eq=self.t
        for u,v in zip(A,B):
            if u!=v:
                self.add([-eq,u,-v])
                eq=self.conj([eq,-self.conj([u,-v]),-self.conj([-u,v])])
    def table(self,V,rows):
        @lru_cache(None)
        def node(i,seq):
            if not seq:return -self.t
            if len(seq)==1<<(len(V)-i):return self.t
            l=node(i+1,tuple(v>>1 for v in seq if not v&1))
            r=node(i+1,tuple(v>>1 for v in seq if v&1))
            if l==r:return l
            return -self.conj([-self.conj([-V[i],l]),-self.conj([V[i],r])])
        self.add([node(0,tuple(rows))])

def evasion(G):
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

def solve(d,p,b,secs,counts=None):
    s=len(p);h=2*s;P=list(range(s));B=list(range(s,h));g=seed(p,b)
    X=list(range(h+1,h+1+23-d-s));Y=list(range(h+1+len(X),24));R=P+X
    F=(1<<24)-1;tbl=tables(p,b);f=CN();t=f.t;E=[[-t]*24 for _ in range(24)]
    # In the two specified size branches, all private groups are fixed,
    # including their distinguished representatives. Relabel extras only
    # within the same group or within the remaining shared vertices.
    known={}
    if counts:
        j=0
        for i,k in enumerate(counts):
            for v in X[j:j+k-1]:known[v]=i
            j+=k-1
    try:
        for i,j in combinations(range(24),2):
            if j<=h:v=t if g[i]>>j&1 else -t
            elif i==h:v=t if j in Y else -t
            elif i in B and j in known:v=t if i==s+known[j] else -t
            elif counts and i in P and j in known and i!=known[j]:v=-t
            elif i in known and j in known and known[i]!=known[j]:v=-t
            else:v=f.var()
            E[i][j]=E[j][i]=v
        for u in range(24):f.bound(E[u],7)
        for vs,rows in zip((X,Y),tbl):
            for z in vs:
                allowed=rows
                if counts and z in X:
                    if z in known:allowed=[v for v in rows if v>>s==1<<known[z]]
                    else:allowed=[v for v in rows if (v>>s).bit_count()>=2]
                f.table(E[z][:h],allowed)
            for u,v in zip(vs,vs[1:]):
                if known.get(u)==known.get(v):f.lex(E[u][:h],E[v][:h])
        if not counts:
            for i,j in combinations(P,2):
                if (p[i]^p[j]|b[i]^b[j])&~((1<<i)|(1<<j)):continue
                f.lex([E[v][z] for v in (i,i+s) for z in X+Y],
                      [E[v][z] for v in (j,j+s) for z in X+Y])
        pr={(z,i):f.conj([E[z][v] if v==s+i else -E[z][v] for v in B])
            for z in X for i in P}
        if not any(p):
            for z,w in combinations(X,2):
                for i in P:
                    for j in P:
                        if i!=j:f.add([-pr[z,i],-pr[w,j],-E[z][w]])
            for i in P:
                # Every nonsingleton private group must have an outside
                # splitter, or the group can be projected to one vertex.
                evidence=[]
                for w in X+Y:
                    group=[(z,pr[z,i]) for z in X if z!=w]
                    hit=-f.conj([-E[w][i]]+[-f.conj([m,E[z][w]]) for z,m in group])
                    miss=-f.conj([E[w][i]]+[-f.conj([m,-E[z][w]]) for z,m in group])
                    evidence.append(f.conj([hit,miss,-pr[w,i] if w in X else t]))
                for z in X:f.add([-pr[z,i]]+evidence)
        for ss in combinations(B+Y,s-1):
            f.add([f.conj([-E[u][v] for u in ss]) for v in R])
        for u in B:
            f.add([f.conj([E[u][v],E[u][w],-E[v][w]]) for v,w in combinations(R,2)])
        for u in range(24):
            for v in range(24):
                if u!=v:f.add([f.conj([E[u][w],-E[v][w]]) for w in range(24)
                               if w not in (u,v)])
        f.sol.conf_budget(450)
        if f.sol.solve_limited() is False:return "column-UNSAT",0
        holes=[]
        for x in R+B+Y:
            D={z:f.var() for z in R if x!=z and E[x][z]!=t}
            holes.append(D)
            f.bound([-v for v in D.values()],len(D)-4);f.bound(list(D.values()),6)
            for z,v in D.items():
                f.add([-v,-E[x][z]])
                L=[f.conj([D[w],E[z][w]]) for w in D if z!=w]
                f.bound(L,2,v);f.bound([-u for u in L],len(L)-2,v)
        end=monotonic()+secs;models=0
        while monotonic()<end:
            f.sol.conf_budget(400);ok=f.sol.solve_limited()
            if ok is None:continue
            if not ok:return "completion-UNSAT",models
            pos=set(f.sol.get_model());models+=1
            G=[sum(1<<j for j,v in enumerate(a) if v in pos) for a in E]
            changed=False
            for D in holes:
                W=[z for z,v in D.items() if v in pos]
                for i,j,k in combinations(W,3):
                    if G[i]>>j&1 and G[i]>>k&1 and G[j]>>k&1:
                        f.add([-D[i],-D[j],-D[k],-E[i][j],-E[j][k],-E[i][k]])
                        changed=True
            private=[[i]+[z for z in X if pr[z,i] in pos] for i in P]
            ma=sum(x.bit_count() for x in p)//2
            for A in product(*private):
                es=[E[u][v] for u,v in combinations(A,2) if G[u]>>v&1]
                if len(es)>ma:
                    f.add([-pr[z,i] for i,z in enumerate(A) if z in X]+[-w for w in es[:ma+1]])
                    changed=True
            for x in range(24):
                rem=F&~(G[x]|1<<x)
                while rem:
                    K=comp(G,rem);rem^=K
                    if K.bit_count()>=10:continue
                    f.add([E[x][u] for u in bits(K)]+[
                        f.conj([-E[x][v],-f.conj([-E[u][v] for u in bits(K)])])
                        for v in range(24) if v!=x and not (K>>v&1)])
                    changed=True
            cls=set()
            for a in paths(G,6):
                cls.add(frozenset(v for i,j in combinations(range(6),2)
                    for v in [(-1 if j==i+1 else 1)*E[a[i]][a[j]]] if v!=-t))
            if cls:
                for c in sorted(cls,key=lambda a:(len(a),tuple(sorted(a))))[:700]:f.add(c)
                changed=True
            if changed:continue
            T=evasion(G)
            if T is not None:
                print("COUNTEREXAMPLE",G,"P5/P6 sets",*[sum(1 for _ in paths(G,k)) for k in (5,6)],
                      "cop multisets lex evasion masks",
                      [int(T[c]) for c in combinations_with_replacement(range(24),3)],flush=True)
                return "EVADES",models
            f.add([(-1 if G[i]>>j&1 else 1)*E[i][j] for i,j in combinations(range(24),2)
                   if abs(E[i][j])!=t])
        return "TIME",models
    finally:f.sol.delete()

end=monotonic()+261
L=[a for a in combinations_with_replacement(range(1,7),5)
   if 0<=16-sum(a)<=14 and all(n+16-sum(a)>=2 for n in a)]
assert len(L)==95
for i in [45,69]:
    print("(7,7,5) final size",i,L[i],solve(7,(0,)*5,(0,)*5,16,L[i]),flush=True)
jobs=allroots(7,6)
print("(7,7,6) orbits by representative edge count",
      sorted(Counter(sum(x.bit_count() for x in p)//2 for p,c,b in jobs).items()),flush=True)
results=Counter();openroots=[];nmodels=0
for j,(p,code,b) in enumerate(jobs):
    if monotonic()>end:
        openroots.extend((pp,c,"unstarted") for pp,c,_ in jobs[j:])
        break
    st,m=solve(7,p,b,min(4,max(.05,end-monotonic())))
    results[st]+=1;nmodels+=m
    if st in ("TIME","EVADES"):openroots.append((p,code,st))
    if st=="EVADES":break
print("(7,7,6) exact outcomes",dict(results),"models",nmodels,
      "unfinished (representative masks,leaf-code,status)",openroots,flush=True)
```
