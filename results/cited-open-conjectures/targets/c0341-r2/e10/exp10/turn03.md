```python
from collections import defaultdict, Counter
from itertools import combinations, product
from fractions import Fraction
from math import lcm
import numpy as np
import networkx as nx
from scipy.optimize import linprog

def e(a,b):
    return min(a,b),max(a,b)

def bd(p):
    return [e(p[i-1],p[i]) for i in range(len(p))]

def canon(p):
    return min(tuple(a[i:]+a[:i]) for a in (p,p[::-1]) for i in range(len(p)))

faces=[]
for s in (0,1):
    polys=[list(range(38))]
    for i in (1,2,3):
        x=(-i+s)%38
        y=(x+9*i+1)%38
        p,=[p for p in polys if x in p and y in p]
        polys.remove(p)
        a,b=sorted((p.index(x),p.index(y)))
        polys.extend([p[a:b+1],p[b:]+p[:a+1]])
    faces.extend(polys if not s else [p[::-1] for p in polys])
faces.sort(key=canon)
own=defaultdict(list)
for i,p in enumerate(faces):
    for ed in bd(p):
        own[ed].append(i)
D=nx.Graph()
for ed,(i,j) in sorted(own.items()):
    D.add_edge(i,j,primal=ed)

def setup(pair):
    path=nx.shortest_path(D,*pair)
    neg={D[x][y]["primal"] for x,y in zip(path,path[1:])}
    H=nx.Graph()
    for x,y in own:
        for s in (0,1):
            H.add_edge(x+38*s,y+38*(s^((x,y) in neg)))
    core=sorted(v for v in H if H.degree(v)!=2)
    ix={v:i for i,v in enumerate(core)}
    direct=H.subgraph(core).copy()
    threads=[]
    for u in core:
        for v in H[u]:
            if v in ix:
                continue
            p=[u,v]
            while p[-1] not in ix:
                p.append(next(x for x in H[p[-1]] if x!=p[-2]))
            if p[0]<p[-1]:
                threads.append(p)
    segs=sorted([list(e(x,y)) for x,y in direct.edges]+threads)
    loc={ed:j for j,p in enumerate(segs) for ed in map(e,p[:-1],p[1:])}
    assert len(loc)==88 and all(len(p)%2==0 for p in segs)
    long=[j for j,p in enumerate(segs) if len(p)>2]
    li={j:len(core)+h for h,j in enumerate(long)}
    assert len({u for j in long for u in (segs[j][0],segs[j][-1])})==2*len(long)
    n=len(core)+len(long)
    W=np.array([1]*len(core)+[len(segs[j])-2 for j in long]+[0])
    rows=set()
    for r in sorted(H):
        def dfs(p):
            for v in H[p[-1]]:
                if v==r and len(p)>=3 and len(p)%2 and p[1]<p[-1]:
                    assert len(p)==11
                    rows.add(tuple(sorted({loc[ed] for ed in bd(p)})))
                if len(p)<11 and v>r and v not in p:
                    dfs(p+[v])
        dfs([r])
    # Different physical cycles with identical segment sets impose the same row.
    rows=sorted(frozenset(r) for r in sorted(rows))
    # A size-six cover is minimal: twelve unbranched faces each need a hit.
    def first(chosen,available,left):
        if not left:
            return tuple(sorted(chosen))
        if len(chosen)==6:
            return None
        row=min((r&available for r in left),key=lambda r:(len(r),tuple(sorted(r))))
        for j in sorted(row,key=lambda j:(-sum(j in r for r in left),j)):
            available=available-{j}
            ans=first(chosen+[j],available,[r for r in left if j not in r])
            if ans is not None:
                return ans
    F=first([],set(range(len(segs))),rows)
    assert len(F)==6 and all(any(r.intersection(F)=={j} for r in rows) for j in F)

    # At an extreme normalized seed weight, the positive support induces a
    # stable-set facet (scale M to 1). Except for an edge facet, that facet
    # has a tight set avoiding both ends of each edge. At a positive
    # degree-two vertex, swapping its other neighbor for it shows its weight
    # is <= either neighbor's. Thus thread interiors have a common weight
    # <= both terminals; partially supported threads are impossible.
    # An edge-supported solution has defect <= -1/2, dominated by -1/11
    # from unit weights on any private 11-cycle of a minimal repair set.
    A=[]
    for j in long:
        for v in (segs[j][0],segs[j][-1]):
            row=[0]*(n+1)
            row[li[j]],row[ix[v]]=1,-1
            A.append(row)
    for S in nx.find_cliques(nx.complement(direct)):
        S=set(S)
        row=[int(v in S) for v in core]
        for j in long:
            p=segs[j]
            row.append((len(p)-2)//2-int(p[0] in S and p[-1] in S))
        A.append(row+[-1])
    # Maximal direct-core stable sets suffice: adding an unblocked terminal
    # costs at most one thread weight, no more than its own weight.
    A=np.array(A,dtype=np.int64)
    alpha=int(max(A[:, :-1].sum(axis=1)))
    opts=[(li[j],) if j in li else (ix[segs[j][0]],ix[segs[j][-1]]) for j in F]
    return A,W,alpha,opts,[e(segs[j][0],segs[j][1]) for j in F],core,segs,long

def integers(nums):
    qs=[Fraction(float(x)).limit_denominator(100000) for x in nums]
    den=lcm(*(x.denominator for x in qs))
    return np.array([int(x*den) for x in qs],dtype=object),den

def optimize(A,W,opts):
    n=len(W)
    b=np.zeros(len(A))
    seen=set()
    best=None
    for assignment in product(*opts):
        p=tuple(sorted(assignment))
        if p in seen:
            continue
        seen.add(p)
        c=np.zeros(n,dtype=int)
        c[-1]=11
        for j in p:
            c[j]+=1
        res=linprog(c,A_ub=A,b_ub=b,A_eq=W[None,:],b_eq=[1],method="highs-ds")
        assert res.success
        x,den=integers(res.x)
        assert min(x)>=0 and W@x==den and max(A@x)<=0
        # Exact weak-duality certificate of optimality for every branch.
        yz,h=integers(list(res.ineqlin.marginals)+list(res.eqlin.marginals))
        y,z=yz[:-1],yz[-1]
        assert max(y)<=0 and min(h*c-y@A-z*W)>=0
        assert h*(c@x)==den*z
        delta=5-Fraction(int(z),h)
        if best is None or delta>best[0]:
            best=(delta,x,den)
    return best,len(seen)

hist=Counter()
for pair in combinations(range(8),2):
    A,W,alpha,opts,F,core,segs,long=setup(pair)
    (value,x,den),branches=optimize(A,W,opts)
    hist[value]+=1
    print(pair,"seed alpha",alpha,"representative 6-repair optimum",str(value),
          "certified LP branches",branches,"repair edges",F,flush=True)
    if value==0:
        print("GLOBAL optimum attained: denominator",den,
              "terminal weights",dict(zip(core,x[:len(core)])),
              "thread weights",[(segs[j],x[len(core)+i]) for i,j in enumerate(long)],
              "cleared seed M",x[-1],flush=True)
print("exact sample optimum histogram:",dict(hist))
```
