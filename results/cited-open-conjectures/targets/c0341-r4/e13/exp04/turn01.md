```python
from pathlib import Path
import tempfile, sys
work = Path(tempfile.mkdtemp(prefix="punctured_H_", dir=".")).resolve()
print("WORK", work, flush=True)
(work / "disks.py").write_text(r'''
import math
from collections import Counter
from functools import lru_cache
from fractions import Fraction as Q
import numpy as np
import networkx as nx
from scipy.optimize import linprog
from scipy.sparse import csr_matrix, bmat
from scipy.sparse.csgraph import shortest_path

H = nx.Graph()
H.add_nodes_from(range(16))
paths = {}
def chain(u,v,l):
    interior = list(range(len(H),len(H)+l-1))
    p = [u]+interior+[v]
    nx.add_path(H,p)
    paths[u,v],paths[v,u] = p,p[::-1]
for j in range(4):
    chain(j,(j+1)%4,1)
faces = []
def face(*vs):
    f = sum((paths[u,v][:-1] for u,v in zip(vs,vs[1:]+vs[:1])),[])
    assert len(set(f)) == len(f) == 13
    faces.append(f)
for i in range(2):
    w,x = i,i+2
    a,b,y,c,d,z = range(4+6*i,10+6*i)
    for u,v,l in [(x,a,1),(x,b,1),(y,a,1),(y,b,1),(a,b,11),
                  (y,c,1),(y,d,1),(z,c,1),(z,d,1),(c,d,11),(z,w,7)]:
        chain(u,v,l)
    face(x,a,b)
    face(y,a,b)
    face(y,c,d)
    face(z,c,d)
    face(w,(w+1)%4,x,a,y,c,z)
    face(w,(w-1)%4,x,b,y,d,z)
def edge(u,v):
    return tuple(sorted((u,v)))
inc = {}
for i,f in enumerate(faces):
    for u,v in zip(f,f[1:]+f[:1]):
        inc.setdefault(edge(u,v),[]).append(i)
assert set(inc)=={edge(u,v) for u,v in H.edges}
assert all(len(p)==2 for p in inc.values())
assert (len(H),H.number_of_edges(),len(faces))==(68,78,12)
assert nx.check_planarity(H)[0]
eligible = sorted(e for e,(i,j) in inc.items() if set(faces[i])&set(faces[j])==set(e))

@lru_cache(None)
def disk(e):
    u,v=e
    i,j = inc[e]
    def around(f,u,v):
        h=f.index(u)
        step=-1 if f[(h+1)%13]==v else 1
        p=[f[(h+step*k)%13] for k in range(13)]
        assert p[-1]==v
        return p
    rim=around(faces[i],u,v)[:-1]+around(faces[j],v,u)[:-1]
    assert len(set(rim))==24
    order=rim+sorted(set(H)-set(rim))
    ix={v:i for i,v in enumerate(order)}
    g=nx.Graph()
    g.add_nodes_from(range(68))
    g.add_edges_from((ix[a],ix[b]) for a,b in H.edges if edge(a,b)!=e)
    assert all(g.has_edge(j,(j+1)%24) for j in range(24))
    return rim,g

def glue(e,h,s,sign):
    _,g=disk(e)
    _,b=disk(h)
    # First-rim j is identified with second-rim s+sign*j.
    def back(j):
        return (sign*(j-s))%24 if j<24 else j+44
    G=g.copy()
    G.add_edges_from((back(u),back(v)) for u,v in b.edges)
    assert len(G)==112 and nx.number_of_selfloops(G)==0
    return G

def oddg(G):
    n=len(G)
    a=csr_matrix(nx.to_scipy_sparse_array(G,nodelist=list(range(n)),dtype=np.int32,format="csr"))
    t=bmat([[None,a],[a,None]],format="csr")
    dist=shortest_path(t,directed=False,unweighted=True,indices=np.arange(n,dtype=np.int32))
    return min(dist[j,n+j] for j in range(n))

def pathmasks(n):
    p,q=[0],[0,1]
    for j in range(1,n):
        p,q=q,q+[m|(1<<j) for m in p]
    return q
M=np.array([m for m in pathmasks(24) if not(m&1 and m&(1<<23))],dtype=np.uint32)
assert np.all(M[:-1]<M[1:]) and len(M)==103682
B=((M[:,None]>>np.arange(24,dtype=np.uint32))&1).astype(np.int8)
def twist(s,sign):
    x=np.zeros_like(M)
    for j in range(24):
        x |= ((M>>j)&1)<<((s+sign*j)%24)
    idx=np.searchsorted(M,x)
    assert np.array_equal(M[idx],x)
    return idx

@lru_cache(None)
def table(e):
    rim,g=disk(e)
    adj=[sum(1<<(u-24) for u in g[v] if u>=24) for v in range(24,68)]
    @lru_cache(None)
    def alpha(T):
        if not T: return 0
        # Split components before branching.
        comp=T&-T
        todo=comp
        while todo:
            b=todo&-todo
            todo ^= b
            a=adj[b.bit_length()-1]&T&~comp
            comp |= a
            todo |= a
        if comp!=T:
            return alpha(comp)+alpha(T^comp)
        if T&(T-1)==0: return 1
        v=max((i for i in range(44) if T>>i&1),key=lambda i:(adj[i]&T).bit_count())
        R=T^(1<<v)
        return max(alpha(R),1+alpha(R&~adj[v]))
    ok=np.ones(len(M),dtype=bool)
    avail=np.full(len(M),(1<<44)-1,dtype=np.uint64)
    for j in range(24):
        a=sum(1<<(v-24) for v in g[j] if v>=24)
        if a: avail[B[:,j]!=0] &= np.uint64(((1<<44)-1)^a)
        for k in g[j]:
            if j<k<24 and (k-j) not in (1,23):
                ok &= (B[:,j]&B[:,k])==0
    ts,ix=np.unique(avail[ok],return_inverse=True)
    F=np.full(len(M),-1000,dtype=np.int16)
    F[ok]=np.array([alpha(int(t)) for t in ts],dtype=np.int16)[ix]
    return F

def prices(e,h,s,sign):
    f=table(e)+table(h)[twist(s,sign)]
    valid=np.flatnonzero(f>=0)
    X=np.column_stack([B[valid],f[valid]]).astype(np.int16)
    ms=M[valid]
    c=np.array([1]*24+[88])
    # Off-rim weight t is common; all 24 rim weights are free.
    seed=np.flatnonzero(B[valid].sum(axis=1)<=1)
    rows=set(map(int,seed))
    for it in range(180):
        ids=np.array(sorted(rows))
        sol=linprog(-c,A_ub=X[ids],b_ub=np.ones(len(ids)),bounds=(0,None),method="highs-ds")
        assert sol.success,sol.message
        val=np.einsum("ij,j->i",X,sol.x)
        if val.max()<=1+1e-8: break
        new=np.flatnonzero(val>1+1e-8)
        if len(new)>96:
            new=new[np.argpartition(val[new],-96)[-96:]]
        rows.update(map(int,new))
    else: raise RuntimeError("pricing did not converge")
    wx=[Q(float(x)).limit_denominator(10**6) for x in sol.x]
    D=math.lcm(*(x.denominator for x in wx))
    wi=[int(x*D) for x in wx]
    def sums(w):
        p=[0]
        for x in w: p += [a+x for a in p]
        return np.array(p)
    exact=sums(wi[:12])[ms&4095]+sums(wi[12:24])[ms>>12]+f[valid].astype(np.int64)*wi[24]
    A=int(max(exact)); W=sum(wi[:24])+88*wi[24]
    # Rational covering certificate for the restricted optimum, independent of solver tolerances.
    lam=[(int(id),Q(float(-t)).limit_denominator(10**6))
         for id,t in zip(ids,sol.ineqlin.marginals) if -t>1e-10]
    cov=[sum(l*int(X[id,j]) for id,l in lam)/int(c[j]) for j in range(25)]
    upper=sum(l for id,l in lam)/min(cov)
    unit=int(np.max(f[valid]+B[valid].sum(axis=1)))
    return unit,W,A,Q(W,A),upper,wi,len(valid)
''')
sys.path.insert(0,str(work))
from disks import *
e=(0,1)
rim,g=disk(e)
print("eligible",len(eligible),eligible,"rim01",rim,"off-rim table",sorted(Counter(map(int,table(e))).items()),flush=True)
for s in range(1,24,2):
    G=glue(e,e,s,1)
    og=oddg(G)
    assert nx.check_planarity(G)[0]
    unit,W,A,lo,hi,wi,n=prices(e,e,s,1)
    print("shift",s,"m",G.number_of_edges(),"oddg",og,"masks",n,"unit_alpha",unit,
          "priced W,A",W,A,"restricted interval",str(lo),str(hi),
          "weights" if s==1 else "",wi if s==1 else "",flush=True)
```
