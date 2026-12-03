```python
from itertools import combinations, permutations, product
from functools import lru_cache
from collections import Counter
import networkx as nx
import numpy as np
from time import monotonic

# q=0,1: D (the core plus any matching edge) is a clique. In the
# complement F, D is independent. Suppress isolated D vertices; this
# subtracts equally from n and s. h counts the remaining D vertices.
# In F a copy means that deleting g=1 or 3 vertices leaves a subgraph
# of P4 plus isolates. Test every incident edge as a potential last edge.
start=monotonic()
E=list(combinations(range(5),2))
P=[1<<x for x in range(5)]
pc=int.bit_count
def subpath(es):
    if len(es)>3: return False
    deg=Counter(v for edge in es for v in edge)
    return (len(deg)<=4 and max(deg.values(),default=0)<=2
            and not (len(deg)==3 and len(es)==3))
def subm(t):
    m=t
    while True:
        yield m
        if not m: return
        m=(m-1)&t

@lru_cache(None)
def capacity(t,f,dist):
    # The distinguished D vertex, if present, has exact surviving mask dist.
    # Among all legal completions with up to two other D vertices, tabulate
    # their maximum active count for each vector of required minimum row degrees.
    tab=np.full(244,-32,dtype=np.int16)
    es=[e for i,e in enumerate(E) if f>>i&1]+[(i,5) for i in range(5) if dist>>i&1]
    if not subpath(es): return tab
    subs=[v for v in subm(t) if pc(v)<=2]
    for a,b in combinations(subs+[0],2):
        # Distinct equal nonzero masks are handled below.
        cross=[(i,j) for j,m in ((6,a),(7,b)) for i in range(5) if m>>i&1]
        if subpath(es+cross):
            for x in subm(a):
                for y in subm(b):
                    k=sum(3**i*(((x>>i)&1)+((y>>i)&1)) for i in range(5))
                    tab[k]=max(tab[k],int(bool(a))+int(bool(b)))
    for a in subs:
        if pc(a)!=1: continue
        i=a.bit_length()-1
        if subpath(es+[(i,6),(i,7)]):
            for j in range(3):
                tab[j*3**i]=2
    return tab

def solve_shape(F,g,stats,example):
    f=sum(1<<i for i,(x,y) in enumerate(E) if F.has_edge(x,y))
    b=pc(f)
    # Maximum degree of an edge-critical F is g+3: a witness for an
    # incident edge may not delete that endpoint, and P4 has maximum degree 2.
    autos=[p for p in permutations(range(5)) if all(F.has_edge(i,j)==F.has_edge(p[i],p[j]) for i,j in E)]
    thresh=6 if g==1 else 16
    hmin=4 if g==1 else 7  # q=1,h=6 already exhausted in turn 2
    rs=[r for r in product(*(range(g+4-F.degree(i)) for i in range(5)))
        if sum(r)+b>thresh and sum(r)>=hmin
        and all(r<=tuple(r[i] for i in p) for p in autos)]
    if not rs: return
    R=np.array(rs,dtype=np.int16)
    nr=len(R)
    count=R.sum(axis=1)
    bits=np.array([[(m>>i)&1 for i in range(5)] for m in range(32)],dtype=np.int16)
    Tmin=5-g
    ts=[t for t in range(32) if pc(t)>=Tmin]
    ix={t:sum(1<<j for j,(x,y) in enumerate(E) if (t>>x)&(t>>y)&1) for t in ts}
    hv=np.minimum(count,30)
    def project(t,m):
        j=pc(t)-Tmin
        A=R-bits[m]
        low=np.maximum(0,(A-j)*bits[t])
        k=low@np.array([1,3,9,27,81],dtype=np.int16)
        k=np.where(low.max(axis=1)>2,243,k)
        # Every non-distinguished column outside this residual P4 must
        # be deleted, or meet an X vertex outside T.
        spare=int(bool(m))+j+A@(1-bits[t])
        return k,spare
    def bound(t,f0,d,k,spare):
        c=capacity(t,f0,d)[k]
        return np.where(c<0,-1,c+spare)
    for i,(x,y) in enumerate(E):
        if not f>>i&1: continue
        ub=np.full(nr,-1,dtype=np.int16)
        for t in ts:
            if not (ix[t]>>i&1): continue
            k,spare=project(t,0)
            ub=np.maximum(ub,bound(t,(f^(1<<i))&ix[t],0,k,spare))
        hv=np.minimum(hv,ub)
    # For q=1, D is already a middle-edge-plus-center clique of order s+2.
    # If two X vertices miss at most one D vertex they must miss the same singleton.
    if g==3:
        hv=np.where(((R==0).any(axis=1))&((R<=1).sum(axis=1)>=2),-1,hv)
    eligible=hv>=np.maximum(hmin,R.max(axis=1))
    R,hv,count=R[eligible],hv[eligible],count[eligible]
    if not len(R): return
    nr=len(R)
    U=np.zeros((32,nr),dtype=np.int16)
    for m in range(1,32):
        ub=hv.copy()
        ub=np.where(np.any(R<bits[m],axis=1),-1,ub)
        if g==3:
            singles=(R==1)
            some=(singles & (bits[m]!=0)).any(axis=1)
            omit=(singles & (bits[m]==0)).any(axis=1)
            ub=np.where(some & omit,-1,ub)
        pr={t:project(t,m) for t in ts if t&m}
        for x in range(5):
            if not m>>x&1: continue
            row=np.full(nr,-1,dtype=np.int16)
            for t,(k,spare) in pr.items():
                if t>>x&1:
                    row=np.maximum(row,bound(t,f&ix[t],(t&m)^P[x],k,spare))
            ub=np.minimum(ub,row)
        U[m]=ub

    # For each possible h and row-degree vector enumerate all permissible
    # multisets of nonzero D-column types by exact integer recursion.
    for h in range(hmin,int(hv.max())+1):
        cand=(hv>=h) & (R.max(axis=1)<=h)
        for x in range(5):
            cand &= (R[:,x]==0) | (U[[m for m in range(1,32) if m>>x&1]].max(axis=0)>=h)
        for j in np.flatnonzero(cand):
            r=tuple(map(int,R[j]))
            allowed=[m for m in range(1,32) if U[m,j]>=h]
            wmin=min(map(pc,allowed)); wmax=max(map(pc,allowed))
            if not h*wmin<=sum(r)<=h*wmax: continue
            stats["profiles",h]+=1
            # Add rows instead of ordering h named columns. A state consists
            # of identical partial columns and their multiplicities.
            order=sorted(range(5),key=lambda x:-r[x])
            def gen(level,groups,done):
                if level==5:
                    yield tuple(v for v,c in groups for _ in range(c))
                    return
                x=order[level]
                target=r[x]
                bit=P[x]
                dt=done|bit
                prefixes={m&dt for m in allowed}
                todo=[]
                fixed=[]
                for v,c in groups:
                    no=v in prefixes
                    yes=(v|bit) in prefixes
                    if not no and not yes: return
                    if no and yes: todo.append((v,c))
                    elif no: fixed.append((v,c))
                    else: fixed.append((v|bit,c)); target-=c
                rem=sum(c for _,c in todo)
                if not 0<=target<=rem: return
                def lift(i,need,left,acc):
                    if i==len(todo):
                        yield from gen(level+1,acc,dt)
                        return
                    v,c=todo[i]
                    for s in range(max(0,need-left+c),min(c,need)+1):
                        new=acc.copy()
                        if c>s: new.append((v,c-s))
                        if s: new.append((v|bit,s))
                        yield from lift(i+1,need-s,left-c,new)
                yield from lift(0,target,rem,fixed)
            for cols in gen(0,[(0,h)],0):
                stats["multisets",h]+=1
                if exact(f,cols,g,h,stats):
                    print("COUNTEREXAMPLE g,h,s,X complement mask,D complement masks",
                          g,h,h-(g-1),f,cols,flush=True)
                    raise SystemExit
                if monotonic()-start>267:
                    raise TimeoutError

@lru_cache(maxsize=90000)
def feasible(t,f,act,j):
    k=max(0,len(act)-j)
    if k>2: return False
    edges=[e for i,e in enumerate(E) if f>>i&1]
    if not subpath(edges): return False
    if not k: return True
    for keep in set(combinations(act,k)):
        if subpath(edges+[(x,5+i) for i,m in enumerate(keep) for x in range(5) if m>>x&1]):
            return True
    return False

@lru_cache(maxsize=80000)
def occurs(f,cols,g):
    for t in range(32):
        j=pc(t)-5+g
        if j<0: continue
        act=tuple(sorted(t&m for m in cols if t&m))
        if len(act)>j+2: continue
        ft=sum(1<<i for i,(x,y) in enumerate(E) if f>>i&1 and t>>x&t>>y&1)
        if feasible(t,ft,act,j): return True
    return False

def exact(f,cols,g,h,stats):
    if occurs(f,cols,g): return False
    stats["H-free",h]+=1
    for i in range(10):
        if f>>i&1 and not occurs(f^(1<<i),cols,g): return False
    stats["X-X critical",h]+=1
    for m in set(cols):
        i=cols.index(m)
        for bit in P:
            if m&bit and not occurs(f,cols[:i]+(m^bit,)+cols[i+1:],g): return False
    n=h+5; s=h-(g-1)
    es=[e for i,e in enumerate(E) if f>>i&1]+[(x,5+i) for i,m in enumerate(cols) for x in range(5) if m>>x&1]
    deg=sorted((n-1-sum(v in e for e in es) for v in range(n)),reverse=True)
    k=max(i+1 for i,d in enumerate(deg) if d>=i)
    if deg.count(n-1)>=s-3 or sum(deg[:k])==k*(k-1)+sum(deg[k:]): return False
    # Direct independent verification of edge-criticality by all g deletions.
    def direct(ee):
        return any(subpath([e for e in ee if not any(v in S for v in e)])
                   for S in combinations(range(n),g))
    assert not direct(es) and all(direct(es[:i]+es[i+1:]) for i in range(len(es)))
    return True

for g in (1,3):
    st=Counter()
    shapes=[F for F in nx.graph_atlas_g() if len(F)==5]
    try:
        for i,F in enumerate(shapes):
            solve_shape(F,g,st,None)
            if monotonic()-start>267: raise TimeoutError
    except TimeoutError:
        print("PARTIAL: g,fully finished shapes",g,i,flush=True)
        print(sorted(st.items()),flush=True)
        break
    print("COMPLETE g",g,"all 34 X shapes:",sorted(st.items()),"seconds",round(monotonic()-start,1),flush=True)
```
