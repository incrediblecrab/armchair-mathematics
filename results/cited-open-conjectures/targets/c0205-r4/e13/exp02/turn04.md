```python
from itertools import combinations
from functools import lru_cache
from collections import Counter
import threading, time
import numpy as np
import networkx as nx
from pysat.solvers import Glucose4
from pysat.card import CardEnc
from pysat.formula import IDPool

# All and only the unrestricted join survivors from turn 3.
ids={199,203,204,224,231,233,236,239,240,241,268,270,271,272,273,275,
     303,309,310,311,318,329,331,332,333,337,344,345,346,347,351}
def rooted(T,P,v,parent):
    return ("p" if v in P else "q")+"("+''.join(sorted(
        rooted(T,P,w,v) for w in T[v] if w!=parent))+")"
trees=[(1,0,()),(0,1,())]; seen=set()
for m in range(2,10):
    for T in nx.nonisomorphic_trees(m):
        if m+sum(d==1 for _,d in T.degree())>11: continue
        col=nx.bipartite.color(T)
        for s in (0,1):
            P=sorted(v for v in T if col[v]==s); Q=sorted(set(T)-set(P))
            if max(len(P),len(Q))>5: continue
            key=min(rooted(T,set(P),v,None) for v in T)
            if key not in seen:
                seen.add(key)
                trees.append((len(P),len(Q),tuple((i,j) for i,x in enumerate(P)
                             for j,y in enumerate(Q) if T.has_edge(x,y))))
trees.sort()
cases={}
fid=-1
for f in __import__('itertools').combinations_with_replacement(range(len(trees)),3):
    if sum(trees[i][0] for i in f)!=7 or sum(trees[i][1] for i in f)!=8: continue
    fid+=1
    if fid not in ids: continue
    a,b,E=0,7,[]
    for i in f:
        ap,bq,L=trees[i]
        E.extend((b+y,a+x) for x,y in L)
        a+=ap; b+=bq
    cases[fid]=E
assert fid==353 and set(cases)==ids

P,Q,F=127,32640,32767
pc=np.array([i.bit_count() for i in range(F+1)],dtype=np.int16)
T=np.arange(F+1,dtype=np.int32)
xx=[]; yy=[]
for i,j in combinations(range(15),2):
    rem=F^(1<<i)^(1<<j)
    x=T[((T&rem)==T)&(T!=0)&(T!=rem)]
    xx.append(x);yy.append(rem^x)
X=np.concatenate(xx);Y=np.concatenate(yy); del xx,yy
B=X>>7; C=Y&P; W=X&P; Z=Y>>7; SP=7-pc[W]-pc[C]; SQ=2-SP
lw=3-SP; lz=3-SQ; qa=8-pc[Z]; pa=7-pc[W]
rd=pc[W]*np.maximum(0,4-(7-pc[C]))
cd=pc[Z]*np.maximum(0,4-(8-pc[B]))
mix=(W!=0)&(Z!=0)
base=(rd+cd<=4)&(~mix|((rd<=lw)&(cd<=lz)&(qa>=lw)&(pa>=lz)))
assert X.size==859950
bits=lambda m:[i for i in range(15) if (int(m)>>i)&1]

def closure(b):
    a=b.copy()
    for j in range(15):
        t=a.reshape(-1,2,1<<j)
        t[:,1,:]|=t[:,0,:]
    return a
def mins(b):
    a=closure(b); good=b.copy()
    for j in range(15):
        good.reshape(-1,2,1<<j)[:,1,:]&=~a.reshape(-1,2,1<<j)[:,0,:]
    return T[good]
def domains(E):
    inc=[[i for i,e in enumerate(E) if z in e] for z in range(15)]
    d=list(map(len,inc)); pred=[0]*7;succ=[0]*8
    for u,v in E:
        pred[v]|=1<<u;succ[u-7]|=1<<v
    lo=[2+(d[u]==1) for u,v in E];hi=[11-(d[v]==1) for u,v in E]
    while True:
        old=lo[:],hi[:]
        for z,I in enumerate(inc):
            rem=14-max(0,4-d[z])-sum(lo[i] if z<7 else 13-hi[i] for i in I)
            for i in I:
                if z<7: hi[i]=min(hi[i],lo[i]+rem)
                else: lo[i]=max(lo[i],hi[i]-rem)
        if old==(lo,hi):break
    def tab(n,fn):
        return np.array([fn(bits(b)) for b in range(1<<n)],dtype=np.int32)
    def OR(xs):
        a=0
        for x in xs:a|=x
        return a
    nb=tab(8,lambda L:OR(succ[i] for i in L))
    db=tab(8,lambda L:OR(succ[i]&succ[j] for i,j in combinations(L,2)))
    pn=tab(7,lambda L:OR(pred[i] for i in L))
    def cap(n,off,op):
        return tab(n,lambda L:op([0]+[max(0,4-d[i+off]) for i in L]))
    dr=cap(8,7,sum)[B];dc=cap(7,0,sum)[C]
    hit=nb[B]&C
    ok=(base&(pc[hit]==1)&((hit&db[B])==0)&(pc[nb[B]]+SQ>=3)&(pc[pn[C]]+SP>=3)
        &(cap(8,7,max)[B]<qa)&(cap(7,0,max)[C]<pa)&(dr<=3*qa)&(dc<=3*pa)
        &(~mix|((dr<=3*qa-lw)&(dc<=3*pa-lz))))
    D=[]
    for i,(u,v) in enumerate(E):
        g=ok&((X&(1<<u))!=0)&(hit==(1<<v))&(pc[X]>=lo[i])&(pc[X]<=hi[i])
        D.append((X[g],Y[g]))
    @lru_cache(None)
    def message(z,parent):
        L=[]
        for i in inc[z]:
            if i==parent:continue
            u,v=E[i];child=z^u^v
            allowed=message(child,i)
            shores=D[i][int(z>=7)][allowed]
            a=np.zeros(F+1,bool); a[shores]=True
            L.append(mins(a))
        need=max(0,4-d[z]); avail=(P if z<7 else Q)^(1<<z)
        if need:L.append(T[((T&avail)==T)&(pc==need)])
        union=np.array([0],np.int32)
        for A in sorted(L,key=len):
            a=np.zeros(F+1,bool)
            for b in union:
                r=A[(A&b)==0];a[r|b]=True
            union=mins(a)
            if not len(union):break
        a=np.zeros(F+1,bool);a[union]=True
        return closure(a)[F^D[parent][int(z>=7)]]
    return [(x[g],y[g]) for i,((x,y),(u,v)) in enumerate(zip(D,E))
            for g in [message(u,i)&message(v,i)]]

def test(fid,E):
    D=domains(E); sizes=list(map(lambda t:len(t[0]),D))
    assert min(sizes)>0
    pool=IDPool();cnf=[]
    av={(u,v):pool.id(('a',u,v)) for u in range(15) for v in range(15)
        if u!=v and not (u>=7 and v<7)}
    def card(L,k,op):
        cnf.extend(op(L,bound=k,vpool=pool).clauses)
    light=[a for (u,v),a in av.items() if u<7<=v]
    card(light,4,CardEnc.equals)
    for z in range(15):
        if z<7:
            card([a for (u,v),a in av.items() if u==z],3,CardEnc.equals)
            need=4-sum(v==z for u,v in E)
            if need>0:card([a for (u,v),a in av.items() if v==z],need,CardEnc.atleast)
        else:
            card([a for (u,v),a in av.items() if v==z],3,CardEnc.equals)
            card([a for (u,v),a in av.items() if u==z],
                 4-sum(u==z for u,v in E),CardEnc.equals)
    for i,(xs,ys) in enumerate(D):
        xs=list(map(int,xs));ys=list(map(int,ys))
        xvar=[pool.id(('x',i,z)) for z in range(15)]
        yvar=[pool.id(('y',i,z)) for z in range(15)]
        for (u,v),a in av.items():cnf.append([-xvar[u],-yvar[v],-a])
        opt=[]
        for j,(x,y) in enumerate(zip(xs,ys)):
            o=pool.id(('opt',i,j));opt.append(o)
            cnf.extend([-o,xvar[z]] for z in bits(x))
            cnf.extend([-o,yvar[z]] for z in bits(y))
        cnf.append(opt)
    for i,(u,v) in enumerate(E):
        for j,(s,t) in enumerate(E[:i]):
            if u==s or v==t:
                side='x' if v==t else 'y'
                for z in range(15):cnf.append([-pool.id((side,i,z)),-pool.id((side,j,z))])
    # Seed with all size-two covers that would disconnect the two parts.
    for i,j in combinations(range(15),2):
        cnf.append([a for (u,v),a in av.items() if u<7<=v and i not in (u,v) and j not in (u,v)])
    def forward(adj,z,S):
        x=1<<z
        while True:
            n=x
            for t in bits(x):n|=adj[t]
            n&=F^S
            if n==x:return x
            x=n
    calls=0;added=set();start=time.monotonic()
    with Glucose4(bootstrap_with=cnf) as solver:
        timer=threading.Timer(5.5,solver.interrupt);timer.start()
        try:
            while True:
                calls+=1
                sat=solver.solve_limited(expect_interrupt=True)
                if sat is None or (sat and time.monotonic()-start>5.5):
                    status='budget';break
                if not sat:status='UNSAT';break
                model=set(solver.get_model())
                arcs=list(E)+[e for e,a in av.items() if a in model]
                adj=[0]*15; rev=[0]*15
                for u,v in arcs:adj[u]|=1<<v;rev[v]|=1<<u
                bad=set()
                for i,j in combinations(range(15),2):
                    S=(1<<i)|(1<<j);rem=F^S
                    for z in bits(rem):
                        x=forward(adj,z,S)
                        if x!=rem:bad.add((x,rem^x))
                        y=forward(rev,z,S)
                        if y!=rem:bad.add((rem^y,y))
                if not bad:
                    witnesses={}
                    for sm in [(),*[(i,) for i in range(15)],*combinations(range(15),2)]:
                        S=sum(1<<i for i in sm);rem=F^S
                        assert all(forward(adj,z,S)==rem for z in bits(rem))
                        for u,v in arcs:
                            if (u,v) in witnesses or S&((1<<u)|(1<<v)): continue
                            adj[u]^=1<<v;x=forward(adj,u,S);adj[u]^=1<<v
                            if not x&(1<<v):witnesses[u,v]=(sm,bits(x))
                    assert len(witnesses)==len(arcs)
                    print("COUNTEREXAMPLE",fid,arcs,"sole-crossing certificates",witnesses,flush=True)
                    status='CERTIFIED';break
                for x,y in bad:
                    cl=tuple(a for (u,v),a in av.items() if (x>>u)&(y>>v)&1)
                    if cl not in added:solver.add_clause(cl);added.add(cl)
        finally:timer.cancel();timer.join()
    print(fid,"domains",min(sizes),sum(sizes),"status",status,"calls",calls,
          "connectivity clauses",len(added),flush=True)
    return status
counts=Counter();t0=time.monotonic()
for fid,E in cases.items():
    if time.monotonic()-t0>265:break
    status=test(fid,E);counts[status]+=1
    if status=='CERTIFIED':break
print("joint totals",dict(counts),"unrun",len(cases)-sum(counts.values()),flush=True)
```
