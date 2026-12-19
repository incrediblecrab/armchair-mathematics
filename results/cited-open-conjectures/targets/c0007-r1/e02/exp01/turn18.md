```python
from itertools import combinations, permutations, product
from functools import lru_cache
from collections import defaultdict, Counter
from math import comb, gcd, lcm
from time import monotonic
import numpy as np
import networkx as nx
import sympy as sp
from scipy.spatial import ConvexHull
from scipy.optimize import linprog
from scipy.sparse import csr_matrix, hstack, vstack

start = monotonic()
n = 25
# Necessary order-independent profiles from turn 15. Use only its printed
# last four bounds, Turan's bound, and the AP6 staircase edge cap.
profiles = {
 (1,1):(1,[0,0]), (1,2):(2,[0,0,1]), (1,3):(3,[0,0,1,3]),
 (1,4):(4,[0,1,3,6]), (1,5):(5,[1,3,6,10]),
 (2,1):(2,[0,0,0]), (2,2):(5,[0,1,2,5]), (2,3):(9,[6,11,16,23]),
 (2,4):(11,[12,19,25,33]), (2,5):(12,[16,20,29,37]),
 (3,1):(3,[0,0,0,0]), (3,2):(9,[3,6,10,14]), (3,3):(15,[25,32,39,46]),
 (3,4):(17,[31,39,48,55]), (3,5):(18,[30,39,47,58]),
 (4,1):(4,[0,0,0,0]), (4,2):(14,[15,19,25,30]), (4,3):(21,[45,52,62,70]),
 (4,4):(24,[58,66,77,85]), (4,5):(25,[57,66,74,87])}
def tur(w,k):
    if not k: return 0
    q,r=divmod(w,k)
    return k*comb(q,2)+q*r
def interval(a,b,w):
    if not a or not b: return (0,0) if not w else (1,0)
    mx,tail=profiles[a,b]
    if w>mx: return 1,0
    off=w-(mx+1-len(tail))
    return max(tur(w,a),tail[off] if off>=0 else 0), min(
        comb(w,2)-tur(w,b),comb(w,2) if w<5 else 4*w-10)

def primitive(row):
    d=0
    for v in row: d=gcd(d,abs(int(v)))
    return tuple(int(v)//(d or 1) for v in row)

@lru_cache(None)
def facets(points):
    # Return integer inequalities c0+c1*w+c2*choose(w,2)+c3*e <= 0.
    if not points: return ((1,0,0,0),)
    X=np.array(points,dtype=np.int64)
    D=sp.Matrix((X-X[0]).tolist())
    ix=list(D.rref()[1])
    out=set()
    for vec in D.nullspace():
        den=lcm(*(int(v.q) for v in vec))
        v=np.array([int(x*den) for x in vec])
        eq=primitive([-int(v@X[0]),*v])
        out.update((eq,tuple(-x for x in eq)))
    if not ix: return tuple(sorted(out))
    Y=X[:,ix]
    def add(v,p):
        w=np.zeros(3,dtype=np.int64)
        w[ix]=v
        z=int(w@p)
        vals=X@w-z
        if np.max(vals)>0: w=-w; z=-z; vals=-vals
        assert np.max(vals)<=0
        out.add(primitive([-z,*w]))
    if len(ix)==1:
        add([1],X[Y[:,0].argmax()])
        add([-1],X[Y[:,0].argmin()])
    else:
        for simplex in ConvexHull(Y).simplices:
            T=Y[simplex]
            if len(ix)==3: v=np.cross(T[1]-T[0],T[2]-T[0])
            else:
                x,y=T[1]-T[0]; v=[y,-x]
            add(v,X[simplex[0]])
    return tuple(sorted(out))

atlas=nx.graph_atlas_g()
def ok(g):
    return not any(all(not g.has_edge(i,j) for i,j in combinations(A,2))
                   for A in combinations(g,5)) and not any(
                   all(g.has_edge(i,j) for i,j in combinations(A,2)) for A in combinations(g,6))
Gs=[[g for g in atlas if len(g)==k and ok(g)] for k in range(8)]
pairs=[list(combinations(range(k),2)) for k in range(8)]
def code(g,T):
    return sum(1<<j for j,(a,b) in enumerate(pairs[len(T)]) if g.has_edge(T[a],T[b]))
idx={}
for k in range(2,7):
    for j,g in enumerate(Gs[k]):
        for p in permutations(range(k)): idx[k,code(g,p)]=j
marg={}
for k in range(2,7):
    D=np.zeros((len(Gs[k]),len(Gs[7])),dtype=np.int64)
    for j,g in enumerate(Gs[7]):
        for T in combinations(range(7),k): D[idx[k,code(g,T)],j]+=1
    marg[k]=D

@lru_cache(None)
def canon(t,e,A,B):
    # Canonicalize a root with a distinguished red clique A and blue clique B.
    best=None
    for p in permutations(range(t)):
        old=lambda i,j: pairs[t].index(tuple(sorted((p[i],p[j]))))
        h=sum(((e>>old(i,j))&1)<<l for l,(i,j) in enumerate(pairs[t]))
        a=sum(((A>>p[i])&1)<<i for i in range(t))
        b=sum(((B>>p[i])&1)<<i for i in range(t))
        tag=h,a,b
        if best is None or tag<best: best=tag
    return best

moments={}
for t in range(5):
    k=t+2
    acc={}
    N=n-t
    for j,g in enumerate(Gs[k]):
        V=tuple(range(k))
        adj=[sum(1<<i for i in g[v]) for v in V]
        for T in combinations(V,t):
            ext=tuple(v for v in V if v not in T)
            h=code(g,T)
            for colors in product((0,1,2),repeat=t):
                A=[T[i] for i,c in enumerate(colors) if c==1]
                B=[T[i] for i,c in enumerate(colors) if c==2]
                if any(g.has_edge(u,v) for u,v in combinations(A,2)): continue
                if any(not g.has_edge(u,v) for u,v in combinations(B,2)): continue
                a=sum(1<<i for i,c in enumerate(colors) if c==1)
                b=sum(1<<i for i,c in enumerate(colors) if c==2)
                tag=(t,*canon(t,h,a,b))
                if tag not in acc: acc[tag]=np.zeros((4,len(Gs[k])),dtype=np.int64)
                qualifies=lambda v: v not in A and v not in B and all(
                    not (adj[v]>>x&1) for x in A) and all(adj[v]>>x&1 for x in B)
                I=[v for v in T if qualifies(v)]
                J=[v for v in ext if qualifies(v)]
                u,v=len(I),len(J)
                ei=sum(g.has_edge(x,y) for x,y in combinations(I,2))
                ej=int(v==2 and g.has_edge(*J))
                ex=sum(g.has_edge(x,y) for x in I for y in J)
                acc[tag][:,j]+=(2,2*u+N*v,2*comb(u,2)+N*u*v+N*(N-1)*comb(v,2),
                                2*ei+N*ex+N*(N-1)*ej)
    moments.update({tag:Z@marg[k] for tag,Z in acc.items()})
print("seven-vertex types",len(Gs[7]),"root/common-neighborhood flags",len(moments),
      "setup seconds",round(monotonic()-start,1),flush=True)

def inequalities(m):
    rows=[]; names=[]
    for tag,Z in moments.items():
        t,h,A,B=tag
        a,b=A.bit_count(),B.bit_count()
        pts=[]
        for w in range(26):
            if a+b==0 and w!=25: continue
            if (a,b)==(0,1) and not 6<=w<=m-74: continue
            if (a,b)==(1,0) and not 6<=24-w<=m-74: continue
            l,r=interval(4-a,5-b,w) if a<=4 and b<=5 else (1,0)
            if not a+b: l=r=m
            if l<=r:
                for e in sorted({l,r}): pts.append((w,comb(w,2),e))
        for c in facets(tuple(pts)):
            row=np.array(c,dtype=np.int64)@Z
            if np.max(row)>0:
                rows.append(row); names.append((tag,c))
    return np.stack(rows),names

# A checked separating combination proves a case without trusting the LP
# solver. A zero slack or a time limit does NOT establish SAT or UNSAT.
for m in range(87,91):
    H,names=inequalities(m)
    scales=np.max(np.abs(H),axis=1)
    A=csr_matrix(H/scales[:,None])
    l,N=A.shape
    Aub=hstack((A,-np.ones((l,1))),format="csr")
    res=linprog([0]*N+[1],A_ub=Aub,b_ub=np.zeros(l),
                A_eq=csr_matrix([[1]*N+[0]]),b_eq=[1],bounds=(0,None),
                method="highs",options={"time_limit":max(1,min(46,start+272-monotonic()))})
    print("blue edge count",m,"rows",l,"LP status",res.status,
          "normalized slack",res.fun,flush=True)
    if res.status==0 and res.fun>1e-10:
        y=np.maximum(0,-res.ineqlin.marginals)/scales
        for power in (11,15,19,23,27):
            support=[(i,round(float(z)*10**power)) for i,z in enumerate(y) if z>0]
            cert=[(i,v) for i,v in support if v]
            sums=[sum(w*int(H[i,j]) for i,w in cert) for j in range(N)]
            if min(sums)>0:
                print("EXACT separation",m,"least column",min(sums),
                      "integer multipliers by ((root size,root mask,A,B),facet):",
                      [(names[i],w) for i,w in cert],flush=True)
                break
        else: print("floating separation not certified",flush=True)
    if monotonic()>start+273: break
```
