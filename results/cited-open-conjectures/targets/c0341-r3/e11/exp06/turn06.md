```python
import time, threading
from collections import Counter
from itertools import combinations
from fractions import Fraction
from math import lcm, gcd
import numpy as np
import networkx as nx
from scipy.optimize import linprog
from pysat.solvers import Glucose4

G=nx.Graph()
for i in range(3):
    j=(i+1)%3
    G.add_edges_from([(i,j),(i+3,j+3),(i,i+3)])
    G.add_edges_from((6+i,v) for v in (i,j,i+3,j+3))
E=sorted(tuple(sorted(e)) for e in G.edges())
ix={e:i for i,e in enumerate(E)}
def edge(u,v): return ix[tuple(sorted((u,v)))]
cuts=np.array([[((m>>u)^(m>>v))&1 for u,v in E] for m in range(256)],dtype=np.int64)
autos=[tuple(edge(a[u],a[v]) for u,v in E) for a in nx.algorithms.isomorphism.GraphMatcher(G,G).isomorphisms_iter()]
cycles=[]
def dfs(C):
    if len(C)>=3 and C[1]<C[-1] and G.has_edge(C[0],C[-1]):
        if G.subgraph(C).number_of_edges()==len(C): cycles.append(tuple(C))
    for v in G[C[-1]]:
        if v>C[0] and v not in C: dfs(C+[v])
for u in range(9): dfs([u])

sol=Glucose4()
nv=1
sol.add_clause([1])
def new():
    global nv
    nv+=1
    return nv
def add(*xs):
    if 1 not in xs: sol.add_clause([int(x) for x in xs if x!=-1])
def thresholds(lits,cap):
    T=[1]+[-1]*cap
    for v in lits:
        R=[1]
        for j in range(1,cap+1):
            a,b=T[j],T[j-1]
            if b==-1: R.append(-1); continue
            if a==-1 and b==1: R.append(v); continue
            z=new()
            add(-a,z); add(-b,-v,z); add(-z,a,b); add(-z,a,v)
            R.append(z)
        T=R
    return T
U=[[new() for _ in range(4)] for i in E]
for row in U:
    for a,b in zip(row,row[1:]): add(a,-b)

# This is exactly the complement of the previous saturated-cycle search:
# equal endpoints on every label 1, opposite endpoints on every label 5.
side=[new() for v in G]
add(-side[8])
for i,(u,v) in enumerate(E):
    a,b=side[u],side[v]
    add(U[i][0],-a,b); add(U[i][0],a,-b)
    add(-U[i][-1],a,b); add(-U[i][-1],-a,-b)

bad=[[U[i][-1] for i,d in enumerate(cut) if not d] for cut in cuts]
rigid=[[-row[0],row[-1]] for row in U]
A=list(np.eye(21,dtype=np.int64))+list(-np.eye(21,dtype=np.int64))
b3=[4]*21+[-1]*21
b4=[5]*21+[-1]*21
for C in cycles:
    es=tuple(edge(u,v) for u,v in zip(C,C[1:]+C[:1]))
    for f in range(1,len(C)+1,2):
        for P in combinations(es,f):
            F=np.array([i in P for i in es],dtype=int)
            h=(f-1)//2
            row=np.zeros(21,dtype=np.int64); row[list(es)]=2*F-1
            A.append(row); b3.append(9*h); b4.append(11*h)
            base=2*len(es)-f
            need=(11-base)//2
            dist=np.count_nonzero(cuts[:,es]!=F,axis=1)
            lev=(9+2*dist-base)//2
            T=thresholds([(-x if b else x) for i,b in zip(es,F) for x in U[i]],
                         max(need+1,int(lev.max())))
            if need>0: add(T[need])
            if need>=0:
                for i in es: rigid[i].append(-T[need+1])
            for m in np.flatnonzero(lev>need): bad[m].append(-T[lev[m]])
for r in bad+rigid: add(*r)
A=np.array(A); b3=np.array(b3); b4=np.array(b4); AC=A@cuts.T
assert np.all(AC.max(axis=1)==b4-b3)
units=thresholds([row[-1] for row in U],15)
print("coherent-extremes, irreducible, coordinate-rigid CNF",nv,sol.nof_clauses(),flush=True)

# Exact cut-hull exclusion using combinations of signed-cycle and box
# inequalities, not just individual cycle directions. If w >= 0 has
# w*(Aq-b3-A delta)>0 for every cut, c=w*A is a strict separator.
def separator(q):
    V=(A@q-b3)[:,None]-AC
    lp=linprog(np.ones(len(A)),A_ub=-V.T,b_ub=-np.ones(256),
               bounds=(0,None),method="highs")
    if lp.status==2: return None
    if not lp.success: raise RuntimeError(lp.message)
    w0=[Fraction(float(x)).limit_denominator(10**5) if x>1e-10 else Fraction(0) for x in lp.x]
    den=lcm(*(x.denominator for x in w0))
    w=[int(x*den) for x in w0]
    div=gcd(*w); w=[x//div for x in w]
    nz=[(j,x) for j,x in enumerate(w) if x]
    c=[sum(x*int(A[j,i]) for j,x in nz) for i in range(21)]
    upper=sum(x*int(b3[j]) for j,x in nz)
    cutmax=max(sum(x*int(y) for x,y in zip(c,d)) for d in cuts)
    value=sum(x*int(y) for x,y in zip(c,q))
    assert value>upper+cutmax
    return nz,c,upper,cutmax,value

pals=[m for m in range(512) if m.bit_count()==4]
full=(1<<126)-1
allow=[[sum(1<<j for j,n in enumerate(pals) if 4-q<=(m&n).bit_count()<=5-q)
        for m in pals] for q in range(6)]
adj=[[(v,edge(u,v)) for v in G[u]] for u in range(9)]
bits=np.array([[(m>>v)&1 for m in range(512)] for v in range(9)])
R=np.array([bits[u]*bits[v] for u,v in E])
B=np.vstack([np.ones(512,dtype=int),bits])
def palette(q):
    X=[-1]*9; D=[full]*9
    if 5 in q:
        u,v=E[q.index(5)]; X[u]=0; X[v]=pals.index(240); fixed=[u,v]
    else: X[0]=0; fixed=[0]
    for u in fixed:
        for v,e in adj[u]: D[v]&=allow[q[e]][X[u]]
    def rec(rem,D):
        if not rem: return True
        u=min(rem,key=lambda z:D[z].bit_count())
        choices=D[u]; rem=rem-{u}
        while choices:
            bit=choices&-choices; choices-=bit
            m=bit.bit_length()-1; X[u]=m; T=D[:]
            for w,e in adj[u]:
                if w in rem: T[w]&=allow[q[e]][m]
            if all(T[w] for w in rem) and rec(rem,T): return True
        return False
    if rec(set(range(9))-set(fixed),D):
        masks=[pals[m] for m in X]
        t=[4-(masks[u]&masks[v]).bit_count() for u,v in E]
        assert all(ti<=qi<=ti+1 for ti,qi in zip(t,q))
        return 1,t,masks
    a=np.array(q)
    lp=linprog(np.zeros(512),A_ub=np.vstack([R,-R]),b_ub=np.r_[5-a,a-4],
               A_eq=B,b_eq=[9]+[4]*9,bounds=(0,None),method="highs-ds")
    if not lp.success: return None,None,lp.message
    w={i:Fraction(float(v)).limit_denominator(10**7) for i,v in enumerate(lp.x) if v>1e-10}
    d=lcm(*(v.denominator for v in w.values()))
    y=np.array([int(w.get(i,0)*d) for i in range(512)],dtype=object)
    assert list(B@y)==[9*d]+[4*d]*9
    t=list(4*d-R@y)
    assert all(ti<=qi*d<=ti+d for ti,qi in zip(t,q))
    return d,t,[(i,int(y[i])) for i in w]

def timed(a,t):
    clock=threading.Timer(t,sol.interrupt); clock.start()
    try: return sol.solve_limited(assumptions=a,expect_interrupt=True)
    finally: clock.cancel(); sol.clear_interrupt()

# Cover with verified palette boxes (and their symmetries). Complete
# UNSAT strata exclude a failing integer-hull vertex in that stratum.
start=time.monotonic(); counts=Counter(); exhausted=set(); best=None; bestkey=None
order=[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14]
for sweep in range(1000):
    for k in order:
        if k in exhausted: continue
        if time.monotonic()-start>220: break
        res=timed(([units[k]] if k else [])+[-units[k+1]],1.35)
        if res is False:
            exhausted.add(k); print("exhausted unit count",k,flush=True); continue
        if res is None: counts[k,"timeouts"]+=1; continue
        model=set(sol.get_model())
        q=[1+sum(x in model for x in row) for row in U]
        a=np.array(q); aq=A@a
        assert np.all(aq<=b4) and q.count(5)==k
        assert any(all((v!=1 or not d[i]) and (v!=5 or d[i]) for i,v in enumerate(q)) for d in cuts)
        assert np.all(np.any(((aq-b3)[:,None]-AC)[np.r_[0:21,42:len(A)]]>0,axis=0))
        assert np.all(np.any(A[aq==b4]!=0,axis=0))
        sep=separator(a)
        counts[k,"tested"]+=1
        if sep is not None: counts[k,"exact_outside"]+=1
        d,t,cert=palette(q)
        if d is None:
            print("PRIORITY unrestricted LP failure",q,sep,cert,flush=True)
            raise SystemExit
        counts[k,"integral" if d==1 else "scaled"]+=1
        if sep is not None:
            nz,c,upper,cutmax,value=sep
            key=(sum(abs(x) for x in c),len(nz),sum(x for j,x in nz))
            if bestkey is None or key<bestkey:
                bestkey=key
                best=(''.join(map(str,q)),[(x,A[j].tolist(),int(b3[j])) for j,x in nz],
                      c,upper,cutmax,value,d,cert)
                print("simpler non-cycle separator",best,flush=True)
        for h in autos:
            clause=[]
            for i,ti in enumerate(t):
                lo=max(1,(ti+d-1)//d); hi=min(5,(ti+d)//d)
                if lo>1: clause.append(-U[h[i]][lo-2])
                if hi<5: clause.append(U[h[i]][hi-1])
            add(*clause)
    if time.monotonic()-start>220 or len(exhausted)==15: break
print("exhausted",sorted(exhausted),"counts",sorted(counts.items()),"seconds",round(time.monotonic()-start,1))
```
