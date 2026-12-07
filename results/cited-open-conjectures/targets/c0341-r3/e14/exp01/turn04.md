```python
import os
for key in ("OPENBLAS_NUM_THREADS","OMP_NUM_THREADS","MKL_NUM_THREADS"):
    os.environ[key]="1"
import time, itertools as it, math
from collections import Counter, defaultdict
from fractions import Fraction as F
import networkx as nx
import numpy as np
from scipy.optimize import linprog
from pysat.solvers import Solver

G=nx.icosahedral_graph()
E=sorted(tuple(sorted(e)) for e in G.edges())
idx={e:i for i,e in enumerate(E)}
U=(1<<30)-1
def bits(s):
    while s:
        b=s&-s
        yield b.bit_length()-1
        s-=b
AUT=[[1<<idx[tuple(sorted((a[u],a[v])))] for u,v in E]
     for a in nx.isomorphism.GraphMatcher(G,G).isomorphisms_iter()]
inc=[sum(1<<i for i,e in enumerate(E) if v in e) for v in range(12)]
def reps(n):
    L=[0]
    for d in range(n):
        seen=set(); new=[]
        for s in L:
            for i in bits(U^s):
                t=s|1<<i
                if t in seen: continue
                I=list(bits(t))
                orb={sum(row[j] for j in I) for row in AUT}
                seen.update(orb)
                if any((m&t).bit_count()>2 for m in inc): continue
                if nx.is_bipartite(nx.Graph([E[j] for j in I])): new.append(min(orb))
        L=sorted(new)
    return [s for s in L if not nx.is_connected(nx.Graph([E[j] for j in bits(s)]))]
C=set()
def visit(P):
    for w in G[P[-1]]:
        if w<=P[0] or w in P or any(G.has_edge(w,u) for u in P[1:-1]): continue
        Q=P+[w]
        if len(Q)>=3 and G.has_edge(w,Q[0]):
            C.add(tuple(sorted(idx[tuple(sorted(e))] for e in zip(Q,Q[1:]+Q[:1]))))
        elif len(Q)<7: visit(Q)
for v in G: visit([v])
def comp(n,k):
    if k==1:
        if n>=1: yield (n,)
    else:
        for j in range(1,n-k+2):
            for r in comp(n-j,k-1): yield (j,)+r
def X(i,l): return i*3+l
tabs=[]
for I in sorted(C,key=lambda I:(len(I),I)):
    tab=defaultdict(set)
    for n in (3,5,7):
        for ls in comp(n,len(I)):
            a=[{1:4,2:1,3:3,4:2,5:2}[t] for t in ls]
            f=sum(1<<i for i,l in zip(I,a) if l==4)
            tab[f].add(tuple(X(i,l) for i,l in zip(I,a) if l!=4))
    tabs.append((sum(1<<i for i in I),{f:sorted(v) for f,v in tab.items()}))
def blocker(s):
    J=list(bits(U^s)); cl=[]
    for i in J:
        t=[X(i,l) for l in (1,2,3)]
        cl.append(t); cl.extend([[-u,-v] for u,v in it.combinations(t,2)])
    why={i:set() for i in J}
    for cm,tab in tabs:
        f=cm&s
        for term in tab.get(f,()): cl.append([-x for x in term])
        for i in bits(cm^f): why[i].update(tab.get(f|1<<i,()))
    with Solver(name='g4',bootstrap_with=cl) as sol:
        sol.set_phases([X(i,2) for i in J])
        if not sol.solve(assumptions=[-X(i,3) for i in J]):
            z=90
            for i in J:
                if () in why[i]: continue
                block=[-X(i,3)]
                for term in sorted(why[i]):
                    z+=1
                    for x in term: sol.add_clause([-z,x])
                    block.append(z)
                sol.add_clause(block)
            assert sol.solve()
        m=set(sol.get_model())
        return tuple(4 if s>>i&1 else next(l for l in (1,2,3) if X(i,l) in m) for i in range(30))

M=np.arange(4096)
B=np.asarray([(M>>v)&1 for v in range(12)],dtype=np.int8)
R=np.asarray([B[u]*B[v] for u,v in E],dtype=np.int8)
def recover(a,cap):
    nz=np.flatnonzero(abs(a)>1e-9)
    fs=[F(float(a[i])).limit_denominator(cap) for i in nz]
    d=math.lcm(*(v.denominator for v in fs))
    if d>10**13: return None,0
    y=np.zeros(len(a),dtype=np.int64)
    y[nz]=[v.numerator*(d//v.denominator) for v in fs]
    return y,d
def price(p):
    # t=1/(chi-2). Mask masses total 2t+1; each terminal has mass t.
    # For each edge, its overlap r obeys t-r <= p and r <= 4-p.
    p=np.array(p); H=p!=4
    ok=~np.any(R[~H],axis=0)
    V=B[:,ok]; D=R[H][:,ok]; n=V.shape[1]; m=len(D)
    eq=np.ones((13,n+1),dtype=np.int8)
    eq[0,-1]=-2; eq[1:,:-1]=V; eq[1:,-1]=-1
    A=np.zeros((2*m+1,n+1),dtype=np.int8)
    A[:m,:-1]=-D; A[:m,-1]=1; A[m:2*m,:-1]=D; A[-1,-1]=1
    b=np.r_[p[H],4-p[H],4]
    h=np.r_[1,np.zeros(12,dtype=int)]
    c=np.zeros(n+1,dtype=np.int8); c[-1]=-1
    lp=linprog(c,A_ub=A,b_ub=b,A_eq=eq,b_eq=h,method="highs-ds")
    assert lp.success,lp.message
    primal=dual=None
    for cap in (512,8192,131072,2097152):
        if primal is None:
            y,d=recover(lp.x,cap)
            if d and np.all(y>=0) and np.array_equal(eq@y,h*d) and np.all(A@y<=b*d):
                primal=F(int(y[-1]),d)
        if dual is None:
            z,f=recover(np.r_[lp.eqlin.marginals,lp.ineqlin.marginals],cap)
            if f:
                e,u=z[:13],z[13:]
                if np.all(u<=0) and np.all(e@eq+u@A<=c*f):
                    dual=F(-int(e@h+u@b),f)
        if primal is not None and primal==dual:
            return 2+1/primal
    return ("uncertified",round(-lp.fun,9),str(primal),str(dual))

start=time.monotonic()
L=reps(5)
counts=defaultdict(Counter); examples={}
for j,s in enumerate(L,1):
    p=blocker(s)
    r=price(p); group="blocked3" if 3 in p else "no3"
    counts[group][str(r)]+=1
    examples.setdefault(str(r),(s,''.join(map(str,p))))
    if j%200==0 or j==len(L):
        print("five-unit",j,"of",len(L),"exact prices",dict(counts),
              "elapsed",round(time.monotonic()-start,1),flush=True)
print("first examples per price",examples,flush=True)
```
