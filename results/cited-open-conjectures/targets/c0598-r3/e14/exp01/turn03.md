```python
import itertools as I
from collections import Counter
from functools import lru_cache
import networkx as nx
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool

def ix(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

def adj(G):
    return tuple(sum(1<<j for j in G[i]) for i in range(len(G)))

def add(A,m):
    return tuple(a | ((m>>i & 1)<<len(A)) for i,a in enumerate(A))+(m,)

def p6(A):
    def go(i,avail,left):
        if left == 0:
            return True
        return any(go(j,avail & ~A[i],left-1) for j in ix(A[i]&avail))
    return any(go(i,((1<<len(A))-1)^(1<<i),5) for i in range(len(A)))

def table(A):
    D=[0]*(1<<len(A))
    for m in range(1,len(D)):
        i=(m & -m).bit_length()-1
        D[m]=D[m^(1<<i)] | A[i] | (1<<i)
    return D

def parts(m,D):
    while m:
        t=m & -m
        while t != (u:=D[t]&m):
            t=u
        yield t
        m ^= t

def copwin(A,t):
    while t.bit_count()>1:
        N={i:(A[i]|1<<i)&t for i in ix(t)}
        i=next((i for i in N if any(i!=j and N[i]&~N[j]==0 for j in N)),None)
        if i is None:
            return False
        t ^= 1<<i
    return True

def parked(A,B,D):
    # B is the graph of established moves for the roamer, containing Q first.
    f=len(D)-1
    N=[a|1<<i for i,a in enumerate(B)]
    S=[f & ~m for m in N]
    while True:
        T=S.copy()
        for i,m in enumerate(N):
            for j in ix(m):
                T[i] &= D[S[j]]
        if T==S:
            return S
        S=T

@lru_cache(None)
def pair(A,a,b,same):
    n=len(A)
    ok=[]
    for e in (0,1):
        B=add(add(A,a),b|(e<<n))
        B=add(B,3<<n) if same else add(add(B,1<<n),2<<n)
        if not p6(B):
            ok.append(e)
    return tuple(ok)

def trial(A,d):
    n=len(A); f=(1<<n)-1; D=table(A)
    U=[]; witnesses={}
    for m in range(1,f+1):
        B=add(A,m)
        if not p6(add(B,1<<n)):
            P=parked(A,B,D)
            if all(P):
                witnesses[m]=P
                U.append(m)
    vp=IDPool(); var=vp.id
    sides=(0,1)
    X={(s,m):var(('X',s,m)) for s in sides for m in U}
    P=parked(A,A,D)
    cs=[('q',i,D[1<<i],P[i]) for i in range(n)]
    cs += [(s,m,m,witnesses[m][-1]) for s in sides for m in U]
    T={(k,i,r):var(('T',k,i,r)) for k,i,_,R in cs for r in ix(R)}
    C=[]

    def cap(v,b):
        if len(v)>b:
            C.extend(CardEnc.atmost(v,b,vpool=vp,encoding=EncType.seqcounter).clauses)
    for s,b in enumerate((8,d)):
        cap([X[s,m] for m in U],b)
    for i,a in enumerate(A):
        cap([X[s,m] for s in sides for m in U if m>>i&1],8-a.bit_count())

    for k,i,seen,R in cs:
        req=[] if k=='q' else [-X[k,i]]
        C.append(req+[T[k,i,r] for r in ix(R)])
        if k!='q':
            for r in ix(R):
                C.append([-T[k,i,r],X[k,i]])
        for t in parts(f&~seen,D):
            if not copwin(A,t):
                continue
            for s in sides:
                eligible=[m for m in U if m&t and (k!='q' or not (m>>i&1))]
                gate=var(('exit',k,i,t,s))
                C.append([-gate]+[X[s,m] for m in eligible])
                for r in ix(t&R):
                    C.append([-T[k,i,r],gate])

    def transition(k,i,R,l,j,S,cond):
        for r in ix(R):
            C.append([-T[k,i,r]]+cond+[T[l,j,z] for z in ix(D[1<<r]&S)])
    for i in range(n):
        for j in ix(D[1<<i]):
            transition('q',i,P[i],'q',j,P[j],[])
        for s in sides:
            for m in U:
                if m>>i&1:
                    S=witnesses[m][-1]
                    transition('q',i,P[i],s,m,S,[-X[s,m]])
                    transition(s,m,S,'q',i,P[i],[])

    # Lazy checks on selected representatives: pairwise P6 obstructions,
    # forced cop edges, and static guard departures from a boundary row.
    learned=set(); visits=0
    with Solver(name='g4',bootstrap_with=C) as sol:
        while sol.solve():
            visits+=1
            pos=set(v for v in sol.get_model() if v>0)
            active=[b for b,x in X.items() if x in pos]
            new=set()
            def ins(cl):
                z=tuple(sorted(set(cl)))
                if z not in learned:
                    new.add(z)
            for (s,a),(t,b) in I.combinations(active,2):
                ok=pair(A,min(a,b),max(a,b),s==t)
                if not ok:
                    ins([-X[s,a],-X[t,b]])
                elif ok==(1,):
                    for (k,i),(l,j) in (((s,a),(t,b)),((t,b),(s,a))):
                        for r in ix(witnesses[i][-1]):
                            if T[k,i,r] in pos:
                                ins([-T[k,i,r],-X[l,j]]+
                                    [T[l,j,z] for z in ix(D[1<<r]&witnesses[j][-1])])
            if not new:
                for k,i in active:
                    for t in parts(f&~i,D):
                        if not copwin(A,t):
                            continue
                        rs=[r for r in ix(t&witnesses[i][-1]) if T[k,i,r] in pos]
                        if not rs:
                            continue
                        for s in sides:
                            if any(l==s and j&t and 0 in pair(A,min(i,j),max(i,j),k==s)
                                   for l,j in active):
                                continue
                            el=[X[s,j] for j in U if j&t and
                                0 in pair(A,min(i,j),max(i,j),k==s)]
                            for r in rs:
                                ins([-T[k,i,r]]+el)
            if not new:
                return len(U),visits,active
            for cl in sorted(new):
                sol.add_clause(cl)
            learned.update(new)
    return len(U),visits,None

atlas=nx.graph_atlas_g()
stats=Counter(); survivors={}; examples={}
for d in (8,7):
    for j,G in enumerate(atlas):
        if not (4<=len(G)<=14-d) or not nx.is_connected(G):
            continue
        A=adj(G)
        if p6(A) or copwin(A,(1<<len(A))-1):
            continue
        u,v,act=trial(A,d)
        stats[d,'cores']+=1; stats[d,'rows']+=u; stats[d,'models']+=v
        if act is not None:
            survivors.setdefault(d,[]).append(j)
            examples.setdefault(d,(j,act))
        if stats[d,'cores']%100==0:
            print("progress",d,stats[d,'cores'],"surviving",len(survivors.get(d,[])),flush=True)
    print("d",d,"totals",{k:stats[d,k] for k in ('cores','rows','models')},
          "survivors",survivors.get(d,[]),"first profile",examples.get(d),flush=True)
```
