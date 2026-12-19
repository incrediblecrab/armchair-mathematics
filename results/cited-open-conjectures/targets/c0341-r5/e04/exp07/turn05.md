```python
from itertools import product
from collections import Counter
from functools import lru_cache
from fractions import Fraction as F
from math import lcm, gcd
import random, time
import numpy as np
import networkx as nx
from scipy.optimize import linprog
from scipy.sparse import coo_matrix, bmat, block_diag, csr_matrix, hstack, vstack

# Measure how much the simultaneous seam constraints actually cost. Optimize
# the *unrestricted* joint LP on explicit assemblies, with no invariant-law
# assumption, then certify both bounds independently using exact arithmetic.
def subdiv(n, paths):
    g=nx.empty_graph(n)
    for u,v,d in paths:
        j=len(g)
        nx.add_path(g,[u,*range(j,j+d-1),v])
    return g

P=subdiv(6,[(0,1,3),(0,2,3),(0,3,3),(1,2,3),(1,4,2),
           (2,5,2),(3,4,1),(3,5,1),(4,5,2)])
N=subdiv(4,[(0,1,7),(2,3,7),(0,2,1),(0,3,1),(1,2,1),(1,3,1)])
graphs={'P':P,'N':N}
D=[(a,s) for a in range(9) for s in (1,-1)]
def orient(f,a,s):
    return tuple(f[(a+s*i)%9] for i in range(9))

def bits(m):
    while m:
        b=m&-m
        yield b.bit_length()-1
        m^=b

def tr(m,f):
    return sum(((m>>v)&1)<<i for i,v in enumerate(f))

traces=[m for m in range(512) if not m&((m<<1)|(m>>8))]
tid={m:i for i,m in enumerate(traces)}
def proj(ts):
    return coo_matrix((np.ones(len(ts),dtype=int),([tid[t] for t in ts],np.arange(len(ts)))),
                      shape=(len(traces),len(ts))).tocsr()
def inc(ms,n):
    rc=[(i,j) for j,m in enumerate(ms) for i in bits(m)]
    rr,cc=zip(*rc)
    return coo_matrix((np.ones(len(rr),dtype=int),(rr,cc)),shape=(n,len(ms))).tocsr()

faces={}; sets={}; hubmat={}
for h,g in graphs.items():
    ok,em=nx.check_planarity(g); assert ok
    seen=set()
    fs=[em.traverse_face(u,v,seen) for u in em for v in em[u] if (u,v) not in seen]
    faces[h]=sorted(min(orient(f,a,s) for a,s in D) for f in fs if len(f)==9)
    adj=[sum(1<<u for u in g[v]) for v in g]
    ms=[0]
    for v in g:
        ms += [m|(1<<v) for m in ms if not m&adj[v]]
    sets[h]=ms
    hubmat[h]=(inc(ms,len(g)),vstack([proj([tr(m,f) for m in ms]) for f in faces[h]]))

@lru_cache(None)
def leaf(tag):
    h,i,a,s=tag; g=graphs[h]; f=orient(faces[h][i],a,s)
    inside=sorted(set(g)-set(f))
    full=sum(1<<v for v in inside)
    adj=[(1<<v)|sum(1<<u for u in g[v]) for v in g]
    ms=[]; ts=[]
    for m in sets[h]:
        # Maximal on the interior *conditional on this exact rim trace*.
        covered=0
        for v in bits(m): covered|=adj[v]
        if covered&full==full:
            ms.append(tr(m,inside)); ts.append(tr(m,f))
    assert set(ts)==set(traces)
    return ms,ts,inc(ms,len(inside)),proj(ts),inside

def exactprod(A,x):
    A=A.tocsc(); y=[F(0)]*A.shape[0]
    for j in x:
        for i,k in zip(A.indices[A.indptr[j]:A.indptr[j+1]],A.data[A.indptr[j]:A.indptr[j+1]]):
            y[i]+=int(k)*x[j]
    return y
def joint(h,desc):
    hb,ht=hubmat[h]; ls=[leaf(tag) for tag in desc]
    V=block_diag([hb]+[l[2] for l in ls],format='csr')
    C=hstack([ht,-block_diag([l[3] for l in ls])],format='csr')
    c=np.zeros(V.shape[1],dtype=int); c[:hb.shape[1]]=1
    sol=linprog(c,A_eq=C,b_eq=np.zeros(C.shape[0]),A_ub=-V,b_ub=-np.ones(V.shape[0]),
                bounds=(0,None),method='highs-ds')
    assert sol.success,sol.message
    for limit in (5000,1000000,1000000000):
        x={int(j):F(float(sol.x[j])).limit_denominator(limit) for j in np.flatnonzero(sol.x>1e-10)}
        mass=sum(x[j] for j in x if j<hb.shape[1])
        if min(x.values())>=0 and min(exactprod(V,x))>=1 and not any(exactprod(C,x)): break
    else:
        return None,("unreconstructed primal",sol.fun)
    w=[F(-float(q)).limit_denominator(10000000) for q in sol.ineqlin.marginals]
    d=lcm(*(q.denominator for q in w))
    w=[int(q*d) for q in w]
    div=gcd(*w); w=[q//div for q in w]
    assert min(w)>=0
    tables=[]; off=hb.shape[0]
    for ms,ts,_,_,inside in ls:
        table={t:-1 for t in traces}
        for m,t in zip(ms,ts):
            table[t]=max(table[t],sum(w[off+i] for i in bits(m)))
        tables.append(table); off+=len(inside)
    assert off==len(w)
    A=max(sum(w[i] for i in bits(m))+sum(tb[tr(m,f)] for tb,f in zip(tables,faces[h]))
          for m in sets[h])
    W=sum(w)
    if F(W,A)!=mass:
        return None,("unreconstructed dual",str(mass),W,A)
    return mass,(W,A,3*W-7*A,len(x),lcm(*(q.denominator for q in x)),tuple(w))

rng=random.Random(27451)
tests=[]
for h,l in product('PN',repeat=2):
    for typ in range(3):
        if typ==0: desc=[(l,0,0,1)]*4
        if typ==1: desc=[(l,i,0,1) for i in range(4)]
        if typ==2: desc=[(l,rng.randrange(4),*rng.choice(D)) for _ in range(4)]
        tests.append((h,tuple(desc)))
for k in range(40):
    tests.append((rng.choice('PN'),tuple((rng.choice('PN'),rng.randrange(4),*rng.choice(D))
                                          for _ in range(4))))
start=time.monotonic(); hist=Counter(); failures=[]; best=F(0); first={}
for j,(h,desc) in enumerate(tests):
    m,cert=joint(h,desc)
    if m is None:
        failures.append((j,cert))
    else:
        hist[m]+=1
        if m not in first: first[m]=(h,desc)
        if m>best:
            best=m
            print("record",j,h,desc,"chi_f",str(m),"W,A,margin,support,primal scale",cert[:5],
                  "weights (hub, then each sorted interior)",cert[5],flush=True)
        if j<12:
            print("homogeneous trial",j,h,desc,"exact",str(m),flush=True)
    if time.monotonic()-start>210: break
print("joint LP results",j+1,"hist",[(str(v),hist[v]) for v in sorted(hist)],
      "uncertified",failures,"seconds",round(time.monotonic()-start,1),flush=True)
```
