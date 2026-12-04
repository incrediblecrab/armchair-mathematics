```python
from tempfile import mkdtemp
from pathlib import Path
import sys
work = Path(mkdtemp(prefix="ico_palette_"))
module = r'''
import itertools as it
import math
from fractions import Fraction as Q
import networkx as nx
import numpy as np
from scipy.optimize import linprog

G = nx.icosahedral_graph()
E = sorted(tuple(sorted(e)) for e in G.edges())
ix = {e:i for i,e in enumerate(E)}
u,v = np.array(E).T
bits = ((np.arange(4096)[:,None] >> np.arange(12)) & 1).astype(np.int64)
D = bits[:,u] ^ bits[:,v]
S = 1-2*bits
def cycles():
    def visit(path):
        a,b = path[0],path[-1]
        if len(path)>=3 and a in G[b] and path[1]<b:
            yield tuple(ix[tuple(sorted(e))] for e in zip(path,path[1:]+path[:1]))
        for z in G[b]:
            if z>a and z not in path:
                yield from visit(path+[z])
    for a in range(12):
        yield from visit([a])
C = list(cycles())
induced = [c for c in C if G.subgraph({z for i in c for z in E[i]}).number_of_edges()==len(c)]
def minodd(a,b):
    # Parity double cover; zero even lengths are allowed.
    d=np.full((24,24),999,dtype=int)
    np.fill_diagonal(d,0)
    for x in (0,12):
        for y,w in ((x,a),(12-x,b)):
            d[u+x,v+y]=w
            d[v+x,u+y]=w
    for j in range(24):
        d=np.minimum(d,d[:,j,None]+d[j,None,:])
    return int(d[np.arange(12),np.arange(12)+12].min())
def eligible(p,g=9):
    return minodd(2*p,g-2*p)>=g
def midpoint(p):
    interior=list(np.flatnonzero((p==2)|(p==3)))
    for n in (1,2):
        for ids in it.combinations(interior,n):
            for tail in it.product((1,-1),repeat=n-1):
                q=np.zeros(30,dtype=int)
                q[list(ids)]=(1,)+tail
                if eligible(p+q) and eligible(p-q):
                    return tuple((int(i),int(q[i])) for i in ids)
def cutres(p):
    ds=D[:2048]
    allow=np.flatnonzero(np.all(ds[:,p==4],axis=1))
    return [int(i) for i in allow if eligible(p-ds[i],7)]
def rationals(x):
    return [Q(float(z)).limit_denominator(10**7) for z in x]
def integerize(x):
    den=math.lcm(*(z.denominator for z in x))
    return den,np.array([int(z*den) for z in x],dtype=object)
def price(p):
    # Variable x is total color mass with surplus (palette - 2*marginal) normalized to 1.
    U=np.concatenate((D,1-D),axis=1).T
    rhs=np.r_[2*p,9-2*p]
    sol=linprog(-np.ones(4096),A_ub=U,b_ub=rhs,A_eq=S.T,b_eq=np.ones(12),method="highs")
    assert sol.success,sol.message
    ids=np.flatnonzero(sol.x>1e-9)
    den,x=integerize(rationals(sol.x[ids]))
    assert min(x)>=0 and all(S[ids].T@x==den) and all(U[:,ids]@x<=rhs*den)
    dual=rationals(-sol.eqlin.marginals)+rationals(-sol.ineqlin.marginals)
    dden,y=integerize(dual)
    assert min(y[12:])>=0 and min(S@y[:12]+U.T@y[12:])>=dden
    T=Q(int(sum(x)),den)
    assert T==Q(int(sum(y[:12])+rhs@y[12:]),dden)
    return T,2*T/(T-1)
def palette(p):
    even=2*p
    odd=9-2*p
    # Best possible signed arc costs separately over all class assignments:
    # even edges want equal classes, odd edges want different classes.
    best=minodd(even,odd-1)
    if best<5:
        return ("all partitions excluded by one signed walk",best)
    ds=D[:2048]
    allowed=np.flatnonzero(np.all(ds[:,p==4],axis=1))
    if not len(allowed):
        return ("no cut separates all units",)
    ds=ds[allowed]
    adj=[set() for _ in range(12)]
    for i in np.flatnonzero(p==4):
        a,b=E[i]; adj[a].add(b); adj[b].add(a)
    order=sorted(range(12),key=lambda j:-len(adj[j]))
    c=np.full(12,-1)
    def partitions(j,m):
        if j==12:
            yield c
            return
        a=order[j]
        forbid={c[b] for b in adj[a]}
        for h in range(min(m+1,3)+1):
            if h not in forbid:
                c[a]=h
                yield from partitions(j+1,max(m,h))
                c[a]=-1
    counts=[0,0]
    for part in partitions(0,-1):
        counts[0]+=1
        t=(part[u]!=part[v]).astype(int)
        lo=2*p-2-t; hi=2*p-t
        if np.any(5*ds.max(axis=0)<lo) or np.any(5*ds.min(axis=0)>hi):
            continue
        counts[1]+=1
        if minodd(hi,5-lo)<5:
            continue
        r=linprog(np.zeros(len(ds)),A_eq=np.ones((1,len(ds))),b_eq=[5],
                  A_ub=np.r_[ds.T,-ds.T],b_ub=np.r_[hi,-lo],method="highs")
        assert r.success,r.message
        ids=np.flatnonzero(r.x>1e-9)
        den,x=integerize(rationals(r.x[ids]))
        lhs=ds[ids].T@x
        assert min(x)>=0 and sum(x)==5*den and all(lo*den<=lhs) and all(lhs<=hi*den)
        return ("feasible",tuple(map(int,part)),[(int(allowed[i]),str(Q(int(a),den))) for i,a in zip(ids,x)])
    return ("all partitions excluded",*counts)
'''
(work/"icopal.py").write_text(module)
sys.path.insert(0,str(work))
from icopal import *
from collections import Counter
print("module directory:",work)
print("induced cycle counts:",dict(sorted(Counter(map(len,induced)).items())))
print("s, eligible signed length patterns with <=8 unit arcs, individually fatal even allowing edgewise best classes")
for s in range(5,13):
    good=fatal=0
    for d in range(5):
        if s+d<9 or (s+d)%2==0: continue
        for inc in it.combinations_with_replacement(range(s),d):
            lens=[1]*s
            for j in inc: lens[j]+=1
            if lens.count(1)>8: continue
            good+=1
            fatal+=sum(lens)-sum(z%2 for z in lens)<5
    print(s,good,fatal)
for rec in ["332111344344331323434123411142","123421144244123221424442324443"]:
    p=np.array(list(map(int,rec)))
    print("profile, exact odd girth, midpoint, k=2 residual cuts, four-class result, unrestricted (T,chi):",
          rec,minodd(2*p,9-2*p),midpoint(p),cutres(p),palette(p),tuple(map(str,price(p))),flush=True)
```
