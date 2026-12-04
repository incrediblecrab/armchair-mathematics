```python
import itertools as it, math, time, random
from collections import Counter, deque
from fractions import Fraction
import numpy as np
import networkx as nx
from scipy.optimize import linprog
from scipy.sparse import csr_matrix

R={(0,1),(1,2),(2,3),(0,3)}
C={
"I":[(0,8),(0,11),(1,6),(1,7),(1,11),(2,4),(2,7),(3,4),(3,8),(3,9),(4,5),(4,7),(4,9),(5,6),(5,7),(5,9),(5,10),(6,7),(6,10),(6,11),(8,9),(8,10),(8,11),(9,10),(10,11)],
"C":[(0,4),(0,5),(1,4),(1,7),(2,6),(2,7),(3,5),(3,6),(4,8),(4,9),(5,9),(5,11),(6,10),(6,11),(7,8),(7,10),(8,9),(8,10),(9,11),(10,11)]}
m=np.array([i for i in range(4096) if all(not ((i>>a)&(i>>b)&1) for a,b in R)])
V=np.array([(m>>a)&1 for a in range(12)])
E={e:V[e[0]]*V[e[1]] for e in it.combinations(range(12),2)}
D=E[0,2]-E[1,3]
A=np.vstack([np.ones(len(m),int),V,D])
assert len(m)==1792

def addpath(d,e,w):
    u,v=e
    for p in (0,1):
        a,b=2*u+p,2*v+(p^(w&1))
        t=d[:,a,None]+w+d[None,b,:]
        np.minimum(d,np.minimum(t,t.T),out=d)

def emptydist():
    d=np.full((24,24),1000000,int); np.fill_diagonal(d,0)
    return d

def distof(U):
    d=emptydist()
    for e in sorted(U): addpath(d,e,1)
    return d

def bounds(d,e,k):
    u,v=e; g=2*k+3
    return max(1,(g-int(d[2*u,2*v+1])+1)//2),min(k+1,int(d[2*u,2*v])//2)

def expanded(U,x,k):
    g=2*k+3; G=nx.Graph(); fresh=20
    for side in (0,1):
        def f(u): return u if not side else (u+1)%4 if u<4 else u+8
        for e in sorted(U|set(x)):
            if side and e in R: continue
            ls=[1] if e in R else [1,g-1] if e in U else [2*x[e],g-2*x[e]]
            for w in ls:
                route=[f(e[0]),*range(fresh,fresh+w-1),f(e[1])]; fresh+=w-1
                nx.add_path(G,route)
    assert nx.check_planarity(G)[0] and nx.number_of_selfloops(G)==0
    best=math.inf
    for root in range(20):
        q=deque([2*root]); dd={2*root:0}
        while q:
            i=q.popleft(); nd=dd[i]+1
            if nd>=best: break
            for v in G[i//2]:
                j=2*v+1-(i&1)
                if j==2*root+1: best=nd; break
                if j not in dd: dd[j]=nd; q.append(j)
    assert best==g
    return len(G),G.number_of_edges(),best

# One witness per extremum for an entire box: for s in [lo,hi],
# ALL choices are supported if hi-1 <= k-z <= lo.
def covers(U,box,k):
    keep=np.ones(len(m),bool)
    for e in U: keep &= E[e]==0
    H=[]; b=[]
    for e,(lo,hi) in box.items():
        if hi-1>lo: return False
        if k-lo>0: H.append(-E[e]); b.append(lo-k)
        if k+1-hi<k: H.append(E[e]); b.append(k+1-hi)
    h=np.array(H,int).reshape(-1,len(m))[:,keep]; b=np.array(b,int)
    f=A[:,keep]; ff,hh=csr_matrix(f),csr_matrix(h)
    for target in (-1,1):
        rhs=np.array([2*k+1]+[k]*12+[target])
        r=linprog(np.zeros(f.shape[1]),A_eq=ff,b_eq=rhs,A_ub=hh,b_ub=b,method="highs-ds")
        if r.status==2: return False
        assert r.success
        ix=np.flatnonzero(r.x>1e-9)
        w=[Fraction(float(v)).limit_denominator(10**7) for v in r.x[ix]]
        den=math.lcm(*(v.denominator for v in w))
        w=np.array([int(v*den) for v in w],dtype=object)
        assert np.all(w>=0) and np.array_equal(f[:,ix]@w,rhs.astype(object)*den)
        assert np.all(h[:,ix]@w<=b.astype(object)*den)
    return True

def exhaust(U,box,k,d,stats):
    stats["nodes"]+=1
    while True:
        singles=[]
        for e,(l,h) in box.items():
            a,b=bounds(d,e,k); l,h=max(l,a),min(h,b)
            if l>h: stats["pruned"]+=1; return True
            if (l,h)!=box[e]: box[e]=(l,h)
            if l==h and (d[2*e[0],2*e[1]]>2*l or d[2*e[0],2*e[1]+1]>2*k+3-2*l):
                singles.append((e,l))
        if not singles: break
        for e,s in singles:
            addpath(d,e,2*s); addpath(d,e,2*k+3-2*s)
        if np.min(d[np.arange(0,24,2),np.arange(1,24,2)])<2*k+3:
            stats["pruned"]+=1; return True
    if covers(U,box,k):
        stats["rational boxes"]+=1
        stats["largest box"]=max(stats["largest box"],math.prod(h-l+1 for l,h in box.values()))
        return True
    e=max(box,key=lambda e:box[e][1]-box[e][0])
    l,h=box[e]
    if l==h:
        print("NONMAXIMAL interval: inspect next turn",k,sorted(U),sorted(box.items()),flush=True)
        return False
    mid=(l+h)//2
    for bh in ((l,mid),(mid+1,h)):
        if not exhaust(U,{**box,e:bh},k,d.copy(),stats): return False
    return True

start=time.monotonic(); seen=set(); stats={}; examples={}; stop=False
for rep,k,n in it.product(range(150),(2,3,4),("I","C")):
    if time.monotonic()-start>225 or stop: break
    es=C[n]; sk=nx.Graph(); sk.add_edges_from(sorted(R)+es); sk.remove_nodes_from([1,3])
    paths=[p for p in nx.all_simple_paths(sk,0,2,cutoff=2*k+1) if len(p)==2*k+2]
    if not paths: continue
    rng=random.Random(20261022+rep*1000+k*10+(n=="I"))
    path=rng.choice(paths)
    U=R|{tuple(sorted(e)) for e in zip(path,path[1:])}
    d=distof(U); shuffled=es.copy(); rng.shuffle(shuffled)
    for e in shuffled:
        if e not in U and bounds(d,e,k)[1]==k+1:
            U.add(e); addpath(d,e,1)
    sig=n,k,tuple(sorted(U))
    if sig in seen: continue
    seen.add(sig)
    rest=[e for e in es if e not in U]
    box={e:bounds(d,e,k) for e in rest}
    # Unit skeleton is maximal. The extra g-1 routes parallel to its unit
    # edges are automatic for coloring, but include them for metric propagation.
    for e in U-R: addpath(d,e,2*k+2)
    d1=d.copy(); x={}
    for e in rest:
        a,b=bounds(d1,e,k); assert a<=b
        s=rng.randint(a,b); x[e]=s
        addpath(d1,e,2*s); addpath(d1,e,2*k+3-2*s)
    N,M,og=expanded(U,x,k)
    st=stats.setdefault((n,k),Counter()); st["skeletons"]+=1
    if not exhaust(U,box,k,d,st): stop=True
    if (n,k) not in examples:
        examples[n,k]=(path,len(U),N,M,og)
print("All odd-girth-admissible complementary completions per certified unit skeleton:")
for key in sorted(stats): print(key,dict(stats[key]),"first planted path, unit edges, double n,m,og",examples[key])
```
