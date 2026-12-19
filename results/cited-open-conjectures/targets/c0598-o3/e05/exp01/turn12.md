```python
from itertools import combinations as C, combinations_with_replacement as CR, permutations, product
from functools import lru_cache
from collections import Counter
import time
import numpy as np
from pysat.solvers import Solver

# Independently audit the P5-antineighborhood premise used in turns 6-8.
# Only previously established input: no dominating P4 or paw (turns 2-4).
# No assumed exclusions for C4, claw, diamond, K4, or P5 antineighborhoods.
def graph(n,edges):
    a=[0]*n
    for i,j in edges:a[i]|=1<<j;a[j]|=1<<i
    return tuple(a)
def code(a,q):
    return sum(((a[x]>>y)&1)<<i for i,(x,y) in enumerate(C(q,2)))
def bits(m):
    while m:
        u=m&-m;yield u.bit_length()-1;m-=u
def pack(x):
    return int.from_bytes(np.packbits(x,bitorder="little").tobytes(),"little")
def extend(a,t):
    b=len(a)
    return tuple(m|(((t>>i)&1)<<b) for i,m in enumerate(a))+(t,)
bad4={code(graph(4,es),p) for es in
      [[(0,1),(1,2),(2,3)],[(0,1),(1,2),(2,0),(0,3)]] for p in permutations(range(4))}
F=np.zeros((1024,32),bool);F2=np.zeros((2,64,16,16),bool)
for p in permutations(range(6)):
    a=graph(6,zip(p,p[1:]))
    F[code(a,range(5)),a[5]&31]=1
    F2[(a[4]>>5)&1,code(a,range(4)),a[4]&15,a[5]&15]=1
Fa=F.any(axis=1)
@lru_cache(maxsize=6000)
def pr(b,q):
    T=np.arange(1<<b,dtype=np.int32)
    return sum(((T>>i)&1)<<j for j,i in enumerate(q))
@lru_cache(None)
def cops(b):
    cs=list(CR(range(b),3));return cs,{c:i for i,c in enumerate(cs)}

def build(a,s,parent=None):
    b=len(a);base=5+s;fp=(1<<b)-1
    T=np.arange(1<<b,dtype=np.int32)
    ok=(T&31)!=0
    if s==3:
        missed=sum(1<<i for i in range(5,b) if not a[i]&31)
        ok|=(T&missed)==missed
    if parent is not None:
        aa,tt=parent[:2]
        ok&=np.isin(T&((1<<(b-1))-1),tt)
        qs=(q+(b-1,) for q in C(range(b-1),4))
    else:qs=C(range(b),5)
    for q in qs:
        h=code(a,q)
        if Fa[h]:ok&=~F[h,pr(b,q)]
    T=T[ok];n=len(T);f=(1<<n)-1
    P=np.full((2,n,(n+7)//8),255,np.uint8)
    for q in C(range(b),4):
        ff=F2[:,code(a,q)]
        if ff.any():
            u=pr(b,q)[T]
            P&=~np.packbits(ff[:,:,u],axis=2,bitorder='little')[:,u,:]
    rows=[[int.from_bytes(r.tobytes(),'little')&f for r in p] for p in P]
    if s==3:
        ac=pack((T&31)==0)
        for i in bits(ac):rows[0][i]&=~ac
    n1=[m|pack((T>>i)&1)<<b for i,m in enumerate(a)]
    n0=[fp&~(m|1<<i)|(f^pack((T>>i)&1))<<b for i,m in enumerate(a)]
    n1.extend(int(t)|rows[1][j]<<b for j,t in enumerate(T))
    n0.extend((fp^int(t))|rows[0][j]<<b for j,t in enumerate(T))
    cl=[m|1<<i for i,m in enumerate(n1)]
    cs,ix=cops(b)
    step=[tuple(bits(m|1<<j)) for j,m in enumerate(a)]
    M=[tuple(sorted({ix[tuple(sorted(t))] for t in product(*(step[i] for i in c))}))
       for c in cs]
    return a,T,cl,n1,n0,M

def audit(s,budget):
    start=time.monotonic();end=start+budget
    root=graph(5+s,[(i,i+1) for i in range(4)]+list(C(range(5,5+s),2)))
    base=build(root,s);b0=len(root);low=(1<<b0)-1
    T0=base[1];ix0={int(t):j for j,t in enumerate(T0)}
    n=len(T0);clauses=set();stat=Counter();solver=Solver(name="g4")
    def add(guard,S,tag):
        if guard>=0 and S>>guard&1:return
        key=(guard,S)
        if key in clauses:return
        clauses.add(key);stat[tag]+=1
        solver.add_clause(([-guard-1] if guard>=0 else [])+[i+1 for i in bits(S)])
    for i in range(n):
        co=(base[3][b0+i]|base[4][b0+i])>>b0
        for j in range(i+1,n):
            if not co>>j&1:
                solver.add_clause([-i-1,-j-1]);stat['inconsistent pair']+=1

    def analyze(g,guard,allow,parentcap=None,req=()):
        a,T,cl,n1,n0,M=g;b=len(a);fp=(1<<b)-1
        cs,ix=cops(b);ids=[ix0[int(t)&low] for t in T]
        valid=sum(1<<i for i,j in enumerate(ids) if allow>>j&1)
        full=fp|(valid<<b)
        @lru_cache(None)
        def project(m):
            z=0
            for i in bits(m):z|=1<<ids[i]
            return z
        def need(m,tag):
            if not m&fp:add(guard,project(m>>b),tag)
        for q in C(range(b),4):
            if code(a,q) in bad4:
                m=full
                for i in q:m&=~cl[i]
                need(m,'nondominating P4/paw')
        for i,j in permutations(range(b),2):
            need(full&n1[i]&~cl[j],'no fold')
        # A hole contains a central edge uv with a private neighbor on
        # each side. Otherwise every component is trivially perfect, so
        # two stationary guards and one mobile cop win. For each possible
        # central edge select a necessary witness disjunction; union over
        # all central edges. The edge/nonedge between witnesses is free.
        for u,v in C(range(b),2):
            anti=full&~(cl[u]|cl[v])
            choices=0;allpin=False
            for i in bits(anti):
                for j in bits(anti&n1[i]&~((1<<i)-1)):
                    x=anti&n1[i]&n0[j]
                    y=anti&n1[j]&n0[i]
                    if not x or not y:continue
                    cand=[]
                    if i>=b:cand.append(1<<i)
                    if j>=b:cand.append(1<<j)
                    if not x&fp:cand.append(x)
                    if not y&fp:cand.append(y)
                    if not cand:allpin=True;break
                    choices|=min(cand,key=int.bit_count)
                if allpin:break
            if not allpin:need(choices,'two guards: central edge')
        L=[full&~(cl[i]|cl[j]|cl[k]) for i,j,k in cs]
        if parentcap is not None:
            pg,pL=parentcap;pa,pT=pg[:2];m=len(pa);fl=(1<<m)-1
            idmap={int(t):i for i,t in enumerate(pT)}
            image=np.array(list(range(m))+[m+idmap[a[m]]]+
                           [m+idmap[int(t)&fl] for t in T],int)
            for c,w in zip(cops(m)[0],pL):
                buf=w.to_bytes((m+len(pT)+7)//8,'little')
                L[ix[c]] &= pack(np.unpackbits(np.frombuffer(buf,np.uint8),
                                               bitorder='little')[image])
        while all(L) and all(L[ix[c]]>>r&1 for c,r in req):
            pre={}
            for m in set(L):
                y=0
                for j in bits(m):y|=cl[j]
                pre[m]=y
            P=[pre[w] for w in L];N=L.copy()
            for i,ds in enumerate(M):
                y=L[i]
                for j in ds:
                    y&=P[j]
                    if not y:break
                N[i]=y
            if N==L:break
            L=N
        if not all(L) or not all(L[ix[c]]>>r&1 for c,r in req):
            add(guard,0,'game contradiction');return None
        for w in L:need(w,'opening')
        for c,r in req:
            for j in M[ix[c]]:need(L[j]&cl[r],'reply')
        return L

    alive=(1<<n)-1;child={};last=-1;passes=0
    for rnd in range(7):
        if time.monotonic()>end or not solver.solve():break
        cap=analyze(base,-1,alive)
        if cap is None or not solver.solve():break
        for j in bits(alive):
            if time.monotonic()>end or not solver.solve():break
            if not solver.solve(assumptions=[j+1]):continue
            if j not in child:child[j]=build(extend(root,int(T0[j])),s,base)
            g=child[j];L=analyze(g,j,alive,(base,cap))
            if L is not None:
                # The child represents an arbitrary selected copy of t.
                # If that copy cannot win at a parent placement, no copy
                # of the type at that placement can be a winning robber.
                for i,c in enumerate(cops(b0)[0]):
                    if not L[cops(b0+1)[1][c]]>>b0&1:cap[i]&=~(1<<(b0+j))
        if not solver.solve():break
        na=sum(1<<j for j in bits(alive) if solver.solve(assumptions=[j+1]))
        passes+=1
        if na==alive and len(clauses)==last:break
        last=len(clauses);alive=na
    print('P5 clique antineighbors',s if s<3 else '>=3','types',n,'children',len(child),
          'UNSAT' if not solver.solve() else 'unresolved','passes',passes,
          'clauses',dict(stat),'seconds',round(time.monotonic()-start,1),flush=True)
    solver.delete()
for s in (0,1,2,3):audit(s,60)
```
