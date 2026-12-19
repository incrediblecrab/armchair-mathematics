```python
from itertools import combinations, permutations
from collections import Counter
from functools import lru_cache
from fractions import Fraction as F
from math import gcd, lcm
import random, time
import numpy as np
import networkx as nx
from scipy.optimize import linprog
from scipy.sparse import coo_matrix, block_diag, hstack

# Try to certify the actual worst four-tile P/N assignment, rather than the
# optimum of a stronger requirement that every assignment use the same law.
start = time.monotonic()
rng = random.Random(773901)
faces = list(combinations(range(4),3))
edges = list(combinations(range(4),2))
def bits(m):
    while m:
        u=m&-m
        yield u.bit_length()-1
        m^=u
def trace(m,p):
    return sum(((m>>v)&1)<<i for i,v in enumerate(p))
def subdiv(n,paths):
    g=nx.empty_graph(n)
    for u,v,d in paths:
        j=len(g)
        nx.add_path(g,[u,*range(j,j+d-1),v])
    return g
P=subdiv(6,[(0,1,3),(0,2,3),(0,3,3),(1,2,3),(1,4,2),
           (2,5,2),(3,4,1),(3,5,1),(4,5,2)])
N=subdiv(4,[(0,1,7),(2,3,7),(0,2,1),(0,3,1),(1,2,1),(1,3,1)])
tags=[]; ds=[]; lookup=[]
for h,g in [('P',P),('N',N)]:
    ok,em=nx.check_planarity(g); assert ok
    seen=set()
    fs=[em.traverse_face(u,v,seen) for u in em for v in em[u] if (u,v) not in seen]
    autos=[tuple(a[i] for i in g) for a in nx.isomorphism.GraphMatcher(g,g).isomorphisms_iter()]
    ports={min(tuple(sorted(a[f[(i+3*j)%9]] for j in range(3))) for a in autos)
           for f in fs if len(f)==9 for i in range(3)}
    adj=[(1<<v)|sum(1<<u for u in g[v]) for v in g]
    iss=[0]
    for v in g:
        iss += [m|(1<<v) for m in iss if not m&adj[v]]
    for p in sorted(ports):
        inside=tuple(sorted(set(g)-set(p)))
        full=sum(1<<v for v in inside)
        ms=[]; ts=[]
        for m in iss:
            cv=0
            for v in bits(m): cv|=adj[v]
            if cv&full==full:
                ms.append(trace(m,inside)); ts.append(trace(m,p))
        pairs=[(i,j) for j,m in enumerate(ms) for i in bits(m)]
        rows,cols=zip(*pairs)
        V=coo_matrix((np.ones(len(rows),int),(rows,cols)),shape=(len(inside),len(ms))).tocsr()
        T=coo_matrix((np.ones(len(ts),int),(ts,range(len(ts)))),shape=(8,len(ms))).tocsr()
        di=len(ds); ds.append((V,T,ms,ts,inside))
        stabilizer=[a for a in autos if set(a[v] for v in p)==set(p)]
        for order in permutations(p):
            if order!=min(tuple(a[v] for v in order) for a in stabilizer): continue
            tags.append((h,order))
            ix=tuple(p.index(v) for v in order)
            # Map canonical mask to the mask in the three ordered ports.
            lookup.append((di,tuple(trace(m,ix) for m in range(8))))
nt=len(tags)
assert (len(ds),nt)==(9,45)
print("four ordered faces",faces,"tile choices per face",nt,"assignment count",nt**4,flush=True)

def recon(vals,lim):
    return [F(float(v)).limit_denominator(lim) if abs(v)>1e-10 else F(0) for v in vals]
def mv(A,x):
    # Fast integer certificate verification when safe, exact fallback otherwise.
    d=lcm(*(q.denominator for q in x if q))
    ns=[int(q*d) for q in x]
    if max(map(abs,ns),default=0)*max(1,A.shape[1])<2**62:
        return [F(int(i),d) for i in A@np.array(ns,dtype=np.int64)]
    A=A.tocsc(); y=[F(0)]*A.shape[0]
    for j,q in enumerate(x):
        if not q: continue
        for i,k in zip(A.indices[A.indptr[j]:A.indptr[j+1]],A.data[A.indptr[j]:A.indptr[j+1]]):
            y[i]+=int(k)*q
    return y

@lru_cache(None)
def extends(di,b,q):
    # q is the desired mass of each of the 8 exact traces. Only *verified*
    # positive answers are used to cover assignments; no negative answer
    # from this restricted search is interpreted as a graph obstruction.
    V,T,ms,ts,inside=ds[di]
    z=linprog(np.zeros(len(ms)),A_eq=T,b_eq=q,A_ub=-V,b_ub=[-b]*len(inside),method='highs-ds')
    if not z.success:
        assert z.status==2,z.message
        return False
    for limit in (10000,10000000,1000000000):
        x=recon(z.x,limit)
        if min(x)>=0 and mv(T,x)==list(q) and min(mv(V,x))>=b:
            return True
    raise ArithmeticError(("local certificate",di,b,q))

@lru_cache(None)
def validtags(b,q):
    return np.array([extends(di,b,tuple(q[j] for j in idx)) for di,idx in lookup],dtype=bool)
def projections(root):
    return [tuple(sum(root[m] for m in range(16) if trace(m,f)==t) for t in range(8)) for f in faces]

# A portfolio of common distributions on all 16 corner subsets. Each law
# covers a Cartesian product of four independently computed tile domains.
shape=(nt,)*4
def coverage(b,roots):
    covered=np.zeros(shape,dtype=bool)
    stats=[]
    for j in range(0,len(roots),64):
        flags=np.zeros((4,nt),dtype=np.uint64)
        for k,r in enumerate(roots[j:j+64]):
            assert min(r)>=0 and all(sum(r[m] for m in range(16) if m>>v&1)>=b for v in range(4))
            sizes=[]
            for i,q in enumerate(projections(r)):
                good=validtags(b,q)
                flags[i,good] |= np.uint64(1<<k)
                sizes.append(int(good.sum()))
            stats.append(tuple(sizes))
        left=flags[0,:,None]&flags[1,None,:]
        right=flags[2,:,None]&flags[3,None,:]
        covered |= (left[:,:,None,None]&right[None,None,:,:])!=0
    return covered,stats

def root_orbit(x):
    return sorted({tuple(x[trace(m,p)] for m in range(16)) for p in permutations(range(4))})
def restricted(a,b):
    # All integral laws on the empty set, singletons and pairs. Three-step
    # paths force pair multiplicity <= a-2b. Enumerate deficits from that
    # upper bound; their total cannot exceed 6(a-2b)-(4b-a).
    hi=a-2*b; budget=6*hi-4*b+a
    def tuples(n,left):
        if n==0:
            yield ()
        else:
            for d in range(min(hi,left)+1):
                for rest in tuples(n-1,left-d): yield (d,)+rest
    rs=[]
    for ds0 in tuples(6,budget):
        r=[0]*16
        for (u,v),d in zip(edges,ds0): r[(1<<u)|(1<<v)]=hi-d
        for v in range(4): r[1<<v]=b-sum(r[m] for m in range(16) if m.bit_count()==2 and m>>v&1)
        r[0]=a-sum(r)
        if min(r)>=0: rs.append(tuple(r))
    return rs

rootV=np.array([[m>>i&1 for m in range(16)] for i in range(4)],dtype=int)
def joint(case):
    disks=[ds[lookup[tag][0]] for tag in case]
    key=np.array([[trace(m,f)==lookup[tag][1][t] for m in range(16)]
                  for tag,f in zip(case,faces) for t in range(8)],dtype=int)
    V=block_diag([rootV]+[d[0] for d in disks],format='csr')
    C=hstack([key,-block_diag([d[1] for d in disks])],format='csr')
    c=np.zeros(V.shape[1],int); c[:16]=1
    z=linprog(c,A_eq=C,b_eq=np.zeros(32),A_ub=-V,b_ub=-np.ones(V.shape[0]),method='highs-ds')
    assert z.success,z.message
    for lim in (5000,1000000,1000000000):
        x=recon(z.x,lim)
        if min(x)>=0 and min(mv(V,x))>=1 and not any(mv(C,x)): break
    else: raise ArithmeticError("joint primal")
    val=sum(x[:16])
    w=recon(-z.ineqlin.marginals,10000000)
    d=lcm(*(q.denominator for q in w)); wi=[int(d*q) for q in w]
    div=gcd(*wi); wi=[v//div for v in wi]
    assert min(wi)>=0
    tables=[]; off=4
    for tag,(_,_,ms,ts,inside) in zip(case,disks):
        table=[-1]*8
        for m,t in zip(ms,ts):
            j=lookup[tag][1][t]
            table[j]=max(table[j],sum(wi[off+v] for v in bits(m)))
        assert min(table)>=0
        tables.append(table); off+=len(inside)
    A=max(sum(wi[v] for v in bits(m))+sum(tb[trace(m,f)] for tb,f in zip(tables,faces))
          for m in range(16))
    W=sum(wi); assert F(W,A)==val
    return val,x[:16],(W,A,3*W-7*A,tuple(wi))

uniroot=tuple(4 if m.bit_count()==1 else 7 if m.bit_count()==2 else 0 for m in range(16))
allbound,sz=coverage(25,[uniroot])
assert allbound.all() and sum(uniroot)==58
print("verified uniform 58/25 certificate; domains",sz,flush=True)
first=tags.index(('N',(0,6,9)))
best,_,bc=joint([first]*4)
print("initial lower bound",str(best),"W,A,margin",bc[:3],flush=True)

covered=np.zeros(shape,dtype=bool)
for a,b in [(37,16),(44,19),(51,22),(58,25)]:
    target=F(a,b)
    if target<best: continue
    if (a,b)==(58,25):
        covered=allbound
        print("final certified interval for worst assignment",str(best),str(target),flush=True)
        break
    rs=restricted(a,b)
    new,stats=coverage(b,rs); covered |= new
    print("ratio",str(target),"integer corner laws",len(rs),"covered",int(covered.sum()),
          "uncovered",nt**4-int(covered.sum()),"elapsed",round(time.monotonic()-start,1),flush=True)
    for attempt in range(24):
        if covered.all() or time.monotonic()-start>210: break
        ids=np.flatnonzero(~covered.ravel())
        case=tuple(int(i) for i in np.unravel_index(int(ids[rng.randrange(len(ids))]),shape))
        del ids
        v,law,cert=joint(case)
        if v>best:
            best=v
            print("record assembly",[tags[i] for i in case],"optimum",str(v),
                  "W,A,margin,weights",cert,flush=True)
        if v>target: break
        # The corner law just found is allowed to be completely asymmetric,
        # to use triples and the four-corner set, and to have any denominator.
        # Pad with the empty set to the current target, then reuse everywhere.
        law[0]+=target-v
        den=lcm(*(q.denominator for q in law))
        rt=tuple(int(q*den) for q in law)
        add,_=coverage(den,root_orbit(rt))
        assert add[case]
        old=int(covered.sum()); covered |= add
        print("  unrestricted root",attempt,"assembly optimum",str(v),
              "new assignments certified",int(covered.sum())-old,"remaining",nt**4-int(covered.sum()),
              flush=True)
    if covered.all():
        print("certified interval for worst over all assignments",str(best),str(target),flush=True)
        break
print("local LP cache",extends.cache_info(),"seconds",round(time.monotonic()-start,1),flush=True)
```
