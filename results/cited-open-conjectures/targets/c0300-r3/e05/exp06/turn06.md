```python
from itertools import combinations, permutations, product
from collections import Counter
from fractions import Fraction
from math import lcm
import networkx as nx
import numpy as np
from scipy.optimize import linprog

codes = ["GPq?jG","OqMB?KO?G@?A?B?@?AO?B","OhcGGc@GG?_@?@O?_@K@@",
         "OhcGIC@?GC_@?@?C__K@@","OhdGGC@?G?_@?H?C_GKC@",
         "OlCHGD@?G?_H@@?A`?K?`","Ohc?G?D_o?GPHA??ACGQA"]
pieces = []
for k,code in enumerate(codes):
    g=nx.from_graph6_bytes(code.encode())
    aut=list(nx.isomorphism.GraphMatcher(g,g).isomorphisms_iter())
    for r in sorted(g):
        if g.degree(r)==3 and r==min(f[r] for f in aut):
            h=g.copy()
            h.remove_node(r)
            pieces.append(((k,r),h,tuple(sorted(g[r]))))
q=nx.Graph()
for i in range(7):
    q.add_edges_from([(i,(i+1)%7),(i,7+i),(7+i,7+(i+2)%7)])
q.remove_node(9)
q.remove_edge(0,1)
sharp=nx.Graph([(0,4),(4,1),(0,5),(5,1),(0,2),(2,3),(3,1),(5,6)])
pieces += [("Q",q,(1,2,11)),("S",sharp,(4,6,6))]
P=list(permutations(range(3)))
B=range(4)
NB=[tuple(j for j in B if j!=i) for i in B]
pairs=list(combinations(B,2))
def move(s,p):
    z=[0]*8
    for a,x in enumerate(s):
        z[sum(((a>>j)&1)<<i for i,j in enumerate(p))]=x
    return tuple(z)
def ms(g,t):
    result=[]
    for s in range(8):
        if any(t[i]==t[j] and ((s>>i)^(s>>j))&1 for i,j in combinations(range(3),2)):
            continue
        take={v for i,v in enumerate(t) if s>>i&1}
        if any(g.has_edge(u,v) for u,v in combinations(take,2)):
            continue
        rem=set(g)-set(t)-set().union(*(set(g[v]) for v in take))
        extensions=nx.find_cliques(nx.complement(g.subgraph(rem))) if rem else [[]]
        result.extend((s,sum(1<<v for v in take|set(z))) for z in extensions)
    return result

def rational_point(x,H,rhs,A=None,bounds=None):
    ix=np.flatnonzero(x>1e-10)
    r=[Fraction(float(x[i])).limit_denominator(10**7) for i in ix]
    D=lcm(*(x.denominator for x in r))
    z=np.array([int(a*D) for a in r],dtype=object)
    assert min(z)>=0 and np.array_equal(H[:,ix].astype(object)@z,np.array(rhs,dtype=object)*D)
    if A is not None:
        assert all(A[:,ix].astype(object)@z >= np.array(bounds,dtype=object)*D)
    return D,[(int(k),int(a)) for k,a in zip(ix,z)]

def local(g,ports,d,b):
    cols=ms(g,ports)
    H=np.array([[int(a==s) for a,m in cols] for s in range(8)])
    A=np.array([[(m>>v)&1 for s,m in cols] for v in sorted(g)])
    good=set()
    for ab,ac,bc,abc in product(range(b+1),repeat=4):
        a,c,e=b-ab-ac-abc,b-ab-bc-abc,b-ac-bc-abc
        t=(d-a-c-e-ab-ac-bc-abc,a,c,ab,e,ac,bc,abc)
        if min(t)<0 or any(z and not H[i].any() for i,z in enumerate(t)):
            continue
        lp=linprog(np.zeros(len(cols)),A_eq=H,b_eq=t,A_ub=-A,b_ub=[-b]*len(g),method="highs-ds")
        if lp.status==2:
            continue
        assert lp.success
        rational_point(lp.x,H,t,A,[b]*len(g))
        good.add(t)
    return good

def globaltest(seeds,sharp_laws,d,b):
    families=sorted({(False,(move(s,p),)) for s in seeds for p in P} |
                    {(True,tuple(sorted(move(s,p) for s in sharp_laws))) for p in P})
    idx={f:i for i,f in enumerate(families)}
    act={(k,p):idx[sharpflag,tuple(sorted(move(s,p) for s in fam))]
         for k,(sharpflag,fam) in enumerate(families) for p in P}
    moves=[[(u[i],tuple(NB[i].index(u.index(j)) for j in NB[u[i]])) for i in B]
           for u in permutations(B)]
    def orbit(a):
        res=set()
        for mv in moves:
            t=[0]*4
            for i,(j,p) in enumerate(mv):
                t[j]=act[a[i],p]
            res.add(tuple(t))
        return res
    def repeated(k,i,j):
        flag,fam=families[k]
        return flag and all(not n or not (((s>>i)^(s>>j))&1)
                            for s,n in enumerate(fam[0]))
    seen=set()
    hist=Counter()
    labeled=Counter()
    denominators=Counter()
    unresolved=[]
    for a in product(range(len(families)),repeat=4):
        if a in seen:
            continue
        o=orbit(a)
        seen.update(o)
        if any(all(repeated(a[i],*(NB[i].index(j) for j in trip if i!=j)) for i in trip)
               for trip in combinations(B,3)):
            status="triangle"
        else:
            fam=[families[k][1] for k in a]
            support=[[s for s in range(8) if any(law[s] for law in f)] for f in fam]
            T=[t for t in product(*support)
               if all(not ((t[i]>>NB[i].index(j))&(t[j]>>NB[j].index(i))&1) for i,j in pairs)]
            L=[(i,law) for i,f in enumerate(fam) for law in f]
            H=[]
            rhs=[]
            for i in B:
                H.append([0]*len(T)+[int(j==i) for j,law in L])
                rhs.append(1)
                for s in support[i]:
                    H.append([int(t[i]==s) for t in T]+[-law[s] if j==i else 0 for j,law in L])
                    rhs.append(0)
            H=np.array(H)
            lp=linprog(np.zeros(H.shape[1]),A_eq=H,b_eq=rhs,method="highs-ds")
            if lp.status==2:
                unresolved.append(a)
                status="unresolved"
            else:
                assert lp.success
                D,z=rational_point(lp.x,H,rhs)
                assert sum(n for k,n in z if k<len(T))==d*D
                denominators[D]+=1
                status="certified"
        hist[status]+=1
        labeled[status]+=len(o)
    print("palette",d,b,"templates",seeds,"sharp menu",sharp_laws,
          "classes",dict(hist),"labeled",dict(labeled),"max denominator in 1/d units",
          max(denominators,default=0),"unresolved sample",unresolved[:5],flush=True)

for d,b in [(13,5),(8,3)]:
    F={}
    for name,g,ports in pieces:
        if d==13 and isinstance(name,tuple) and name[0] in (1,4):
            continue
        F[name]=local(g,ports,d,b)
        assert F[name]
    ordinary=[name for name in F if name!="S"]
    orbits={min(move(s,p) for p in P) for name in ordinary for s in F[name]}
    dp={0:(0,())}
    for s in sorted(orbits):
        variants={move(s,p) for p in P}
        mask=sum(1<<i for i,name in enumerate(ordinary) if variants & F[name])
        for old,(cost,seq) in list(dp.items()):
            val=(cost+len(variants),seq+(s,))
            if old|mask not in dp or val<dp[old|mask]:
                dp[old|mask]=val
    cost,seeds=dp[(1<<len(ordinary))-1]
    print("locally verified",len(ordinary),"ordinary types; minimum oriented template cost",cost,
          "seeds",seeds,"sharp",sorted(F["S"]),flush=True)
    globaltest(seeds,sorted(F["S"]),d,b)
```
