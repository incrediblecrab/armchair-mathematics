```python
import itertools as it, time
from functools import lru_cache
from collections import Counter
import networkx as nx
from pysat.solvers import Solver
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType

def bits(m):
    while m:
        b=m&-m
        yield b.bit_length()-1
        m^=b

def adj(G):
    return tuple(sum(1<<j for j in G[i]) for i in range(len(G)))

def add(A,m):
    return tuple(a|((m>>i&1)<<len(A)) for i,a in enumerate(A))+(m,)

def p6(A):
    def more(v,avail,k):
        z=A[v]&avail
        if k==1:
            return bool(z)
        while z:
            b=z&-z
            if more(b.bit_length()-1,avail&~A[v],k-1):
                return True
            z^=b
        return False
    f=(1<<len(A))-1
    return any(more(i,f^(1<<i),5) for i in range(len(A)))

def dilation(A):
    D=[0]*(1<<len(A))
    for m in range(1,len(D)):
        b=m&-m
        D[m]=D[m^b]|b|A[b.bit_length()-1]
    return D

def copwin(A,t):
    while t.bit_count()>1:
        N={i:(A[i]|1<<i)&t for i in bits(t)}
        i=next((i for i in N if any(i!=j and N[i]&~N[j]==0 for j in N)),None)
        if i is None:
            return False
        t^=1<<i
    return True

def parked(A,B,D):
    N=[a|1<<i for i,a in enumerate(B)]
    S=[(len(D)-1)&~b for b in N]
    while True:
        T=S.copy()
        for i,m in enumerate(N):
            for j in bits(m):
                T[i]&=D[S[j]]
        if T==S:
            return T
        S=T

def trial(A,d):
    n=len(A); f=(1<<n)-1; D=dilation(A)
    Q=range(n); N=[list(bits(D[1<<i])) for i in Q]
    park=parked(A,A,D)
    U=[]; pu={}
    for m in range(1,f+1):
        B=add(A,m)
        if not p6(add(B,1<<n)):
            P=parked(A,B,D)
            if all(P):
                U.append(m); pu[m]=P[-1]

    @lru_cache(None)
    def pair(a,b,same):
        ok=0
        for e in (0,1):
            B=add(add(A,a),b|(e<<n))
            B=add(B,3<<n) if same else add(add(B,1<<n),2<<n)
            if not p6(B):
                ok|=1<<e
        return ok
    def rel(a,b,same):
        return pair(min(a,b),max(a,b),same)

    V=IDPool(); v=V.id; C=[]; sides=(0,1)
    X={(s,m):v(('x',s,m)) for s in sides for m in U}
    def cap(lits,b):
        if len(lits)>b:
            C.extend(CardEnc.atmost(lits,b,vpool=V,encoding=EncType.seqcounter).clauses)
    for s,b in enumerate((8,d)):
        cap([X[s,m] for m in U],b)
    for i in Q:
        cap([X[s,m] for s in sides for m in U if m>>i&1],8-A[i].bit_count())

    # P: before the cops move. B: after their joint move, before the robber replies.
    # a negative coordinate -(i+1) is a Q vertex; positive coordinates are masks.
    qs=[-i-1 for i in Q]
    def loc(i): return -i-1
    def see(z): return D[1<<(-1-z)] if z<0 else z
    def pos(s,z,w):
        return s,min(z,w),max(z,w)
    def pv(key,r): return v(('p',key,r))
    def bv(key,r): return v(('b',key,r))
    root=lambda s,z: ('root',s,z)
    def rootadd(k,R,conditional):
        C.append(conditional+[pv(k,r) for r in bits(R)])
        for r in Q:
            if not (R>>r&1):
                C.append([-pv(k,r)])
            C.append([-bv(k,r)]+[pv(k,t) for t in N[r]])
    for z in qs:
        rootadd(root(2,z),park[-1-z],[])
    for s in sides:
        for m in U:
            rootadd(root(s,m),pu[m],[-X[s,m]])
    for i in Q:
        for r in Q:
            for j in N[i]:
                C.append([-pv(root(2,loc(i)),r),bv(root(2,loc(j)),r)])
            for s in sides:
                for m in U:
                    if m>>i&1:
                        C.append([-pv(root(2,loc(i)),r),-X[s,m],bv(root(s,m),r)])
                        C.append([-pv(root(s,m),r),bv(root(2,loc(i)),r)])

    for s in sides:
        for z,w in it.chain(it.combinations_with_replacement(qs,2),it.product(U,qs)):
            key=pos(s,z,w)
            allowed=[m for m in U if (z<0 and not(m>>(-1-z)&1) or z>0 and rel(z,m,True)&1)
                     and not (m>>(-1-w)&1)]
            for r in Q:
                if (see(z)|see(w))>>r&1:
                    C.append([-pv(key,r)])
                C.append([-bv(key,r)]+[pv(key,t) for t in N[r]]+
                         [X[s,m] for m in allowed if m>>r&1])

        # J(s,z,i,r): a reply is available for every move of the Q cop i,
        # when the other mobile cop goes to z. No robber move in between.
        def J(z,i,r): return v(('j',s,z,i,r))
        for z in qs+U:
            for i in Q:
                for r in Q:
                    for j in N[i]:
                        C.append([-J(z,i,r),bv(pos(s,z,loc(j)),r)])
        for i in Q:
            for j in Q:
                for r in Q:
                    for t in N[j]:
                        C.append([-pv(pos(s,loc(i),loc(j)),r),J(loc(t),i,r)])
        for m in U:
            for i in Q:
                for r in Q:
                    cur=pv(pos(s,m,loc(i)),r)
                    C.append([-cur,J(m,i,r)])
                    for j in bits(m):
                        C.append([-cur,J(loc(j),i,r)])
                    for j in N[i]:
                        C.append([-cur,bv(root(2,loc(j)),r)])
        # From the two parked guards, coordinate guard departure with
        # the roaming cop's step into (or within) Q.
        for j in Q:
            for r in Q:
                g=v(('any',s,j,r))
                for m in U:
                    C.append([-g,-X[s,m],bv(pos(s,m,loc(j)),r)])
                for i in N[j]:
                    C.append([-pv(root(2,loc(i)),r),g])
                for b in U:
                    if b>>j&1:
                        for t in sides:
                            C.append([-pv(root(t,b),r),g])

    # A cop fixed at a row b can also release either guard and let it
    # reach a cop-win territory, unless some private exit from it misses b.
    for t in sides:
        for b in U:
            rem=f^b
            while rem:
                T=rem&-rem
                while T!=(T2:=D[T]&rem):
                    T=T2
                rem^=T
                if copwin(A,T):
                    for s in sides:
                        e=v(('static',s,t,b,T))
                        C.append([-e]+[X[s,m] for m in U if m&T and rel(b,m,s==t)&1])
                        for r in bits(T):
                            C.append([-pv(root(t,b),r),e])
    with Solver(name='g4',bootstrap_with=C) as sol:
        models=0
        while sol.solve():
            models+=1
            true=set(i for i in sol.get_model() if i>0)
            active=[a for a,x in X.items() if x in true]
            blockers=[]
            for (s,a),(t,b) in it.combinations(active,2):
                k=rel(a,b,s==t)
                if not k:
                    blockers.append([-X[s,a],-X[t,b]])
                elif k==2:
                    for l,m,k2,m2 in ((s,a,t,b),(t,b,s,a)):
                        for r in bits(pu[m]):
                            cl=[-pv(root(l,m),r),-X[k2,m2],bv(root(k2,m2),r)]
                            if all((-h in true if h<0 else h not in true) for h in cl):
                                blockers.append(cl)
            for s,a in active:
                forced=[X[t,b] for t,b in active if (t,b)!=(s,a) and rel(a,b,s==t)==2]
                if len(forced)>7-a.bit_count():
                    blockers.append([-X[s,a]]+[-i for i in forced[:8-a.bit_count()]])
            if not blockers:
                return models,active
            for cl in blockers:
                sol.add_clause(cl)
        return models,None

start=time.monotonic(); stats=Counter(); survivors=[]
for j,G in enumerate(nx.graph_atlas_g()):
    if not (4<=len(G)<=6 and nx.is_connected(G)):
        continue
    A=adj(G)
    if p6(A) or copwin(A,(1<<len(A))-1):
        continue
    v,a=trial(A,8); stats['cores']+=1; stats['visits']+=v
    if a is not None:
        survivors.append(j)
        if len(survivors)<=2:
            print("first surviving profiles",j,a,flush=True)
    if stats['cores']%10==0:
        print("progress",dict(stats),"survivors",len(survivors),"seconds",round(time.monotonic()-start,1),flush=True)
print("d=8 final",dict(stats),"survivors",survivors,flush=True)
```
