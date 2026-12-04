```python
import itertools, math, time
from fractions import Fraction as Q
import networkx as nx
import numpy as np
from scipy.optimize import Bounds, LinearConstraint, milp
from scipy.sparse import coo_matrix

S = 3215660
G = nx.icosahedral_graph()
E = sorted(tuple(sorted(e)) for e in G.edges())
ei = {e:i for i,e in enumerate(E)}
U = [i for i in range(30) if not (S >> i & 1)]
D = [{4} if S >> i & 1 else {1,2,3} for i in range(30)]

# A bad odd cycle has length <=7. If its core cycle has a chord,
# split it using opposite-parity chord paths: the two odd walks have
# total length <=16, so one is bad and uses fewer core edges.
cycles = []
def visit(path):
    u = path[-1]
    if len(path) >= 3 and G.has_edge(u,path[0]):
        if path[1] < u:
            cycles.append(tuple(ei[tuple(sorted(e))] for e in
                                zip(path,path[1:]+path[:1])))
        return
    if len(path) == 7:
        return
    for v in G[u]:
        if v > path[0] and v not in path and not any(
                G.has_edge(v,w) for w in path[1:-1]):
            visit(path+[v])
for u in range(12):
    visit([u])

cuts = {}
for C in cycles:
    for f in range(1,1<<len(C)):
        if not (f.bit_count() & 1):
            continue
        row = tuple(sorted((e,1 if (f>>j)&1 else -1) for j,e in enumerate(C)
                           if e in U))
        rhs = 9*((f.bit_count()-1)//2) - sum(
            (4 if (f>>j)&1 else -4) for j,e in enumerate(C) if e not in U)
        cuts[row] = min(cuts.get(row,rhs),rhs)
while True:
    old = list(map(frozenset,D))
    for row,rhs in cuts.items():
        low = sum(min(a*p for p in D[e]) for e,a in row)
        assert low <= rhs
        for e,a in row:
            base = low-min(a*p for p in D[e])
            D[e] = {p for p in D[e] if base+a*p <= rhs}
    if old == list(map(frozenset,D)):
        break
cuts = {r:b for r,b in cuts.items()
        if sum(max(a*p for p in D[e]) for e,a in r)>b}
print("S",S,"induced cycle counts", {k:sum(len(c)==k for c in cycles)
      for k in range(3,8)}, "nontrivial signed constraints",len(cuts),
      "domain product",math.prod(map(len,D)),flush=True)

# Exact count by finite-domain variable elimination, using integer factors.
# Skip the count rather than allocate a large intermediate.
dom = {e:np.array(sorted(D[e]),dtype=np.int8) for e in U}
def broadcast(scope,subscope,x):
    return x.reshape(tuple(len(dom[e]) if e in subscope else 1 for e in scope))
factors = {(e,):np.ones(len(dom[e]),dtype=np.int64) for e in U}
for r,b in cuts.items():
    J = tuple(e for e,a in r)
    ok = sum(a*broadcast(J,(e,),dom[e]) for e,a in r) <= b
    factors[J] = ok*factors.get(J,1)
left = set(U)
peak = 0
while left:
    def bucket(e):
        return tuple(sorted(set().union(*(J for J in factors if e in J))))
    e = min(left,key=lambda e:(math.prod(len(dom[j]) for j in bucket(e)),e))
    J = bucket(e)
    size = math.prod(len(dom[j]) for j in J)
    peak = max(peak,size)
    if size > 8200000:
        print("count skipped at bucket size",size,flush=True)
        break
    acc = np.ones(tuple(len(dom[j]) for j in J),dtype=np.int64)
    for K in list(factors):
        if e in K:
            acc *= broadcast(J,K,factors.pop(K))
    K = tuple(j for j in J if j!=e)
    factors[K] = factors.get(K,1)*acc.sum(axis=J.index(e))
    del acc
    left.remove(e)
if not left:
    print("exact eligible labeled profiles",int(factors[()]),"peak table",peak,flush=True)

# Disaggregate w into a positive and negative part for each one-hot
# label. For a selected label j these have box-minimum coefficients
# 3-j and -(4-j). Simultaneously positive parts cannot improve the gap.
obj,lb,ub,integ = [],[],[],[]
def var(c=0,lo=0,hi=1,integer=False):
    i=len(obj)
    obj.append(c); lb.append(lo); ub.append(hi); integ.append(int(integer))
    return i
t=var(7,-np.inf,np.inf)
a=[var(3,-np.inf,np.inf) for _ in range(12)]
x={}; zp={}; zn={}
rr=[]; cc=[]; vv=[]; lower=[]; upper=[]
def add(terms,l=-np.inf,h=np.inf):
    i=len(lower)
    lower.append(l); upper.append(h)
    for j,c in terms:
        if c:
            rr.append(i); cc.append(j); vv.append(c)
for e in U:
    for j in sorted(D[e]):
        x[e,j]=var(integer=True)
        zp[e,j]=var(j-3)
        zn[e,j]=var(4-j)
        add([(zp[e,j],1),(zn[e,j],1),(x[e,j],-1)],h=0)
    add([(x[e,j],1) for j in D[e]],1,1)
for row,b in cuts.items():
    add([(x[e,j],sg*j) for e,sg in row for j in D[e]],h=b)
masks = []
pair = [(1<<u)|(1<<v) for u,v in E]
for m in range(4096):
    if any((m&pair[e])==pair[e] for e in range(30) if S>>e&1):
        continue
    masks.append(m)
    add([(t,1)]+[(a[v],1) for v in range(12) if m>>v&1]+
        [(z[e,j],sg) for e in U if (pair[e]&m)==pair[e] for j in D[e]
         for z,sg in ((zp,-1),(zn,1))],l=0)
assert len(masks)==567
A=coo_matrix((vv,(rr,cc)),shape=(len(lower),len(obj))).tocsc()
start=time.monotonic()
res=milp(obj,integrality=integ,bounds=Bounds(lb,ub),
         constraints=LinearConstraint(A,lower,upper),
         options={"time_limit":90,"mip_rel_gap":0.0})
print("joint optimization:",res.message,"seconds",round(time.monotonic()-start,1),
      "incumbent gap",None if res.fun is None else -res.fun,
      "numerical upper bound",None if getattr(res,"mip_dual_bound",None) is None
      else -res.mip_dual_bound,flush=True)
if res.x is not None:
    p=[4]*30
    for e in U:
        p[e]=max(D[e],key=lambda j:res.x[x[e,j]])
    assert all(sum(sg*p[e] for e,sg in r)<=b for r,b in cuts.items())
    print("incumbent profile","".join(map(str,p)))
    if -res.fun>1e-8:
        rat=lambda z: Q(float(z)).limit_denominator(100000)
        w={e:rat(sum(res.x[zp[e,j]]-res.x[zn[e,j]] for j in D[e])) for e in U}
        av=list(map(lambda i:rat(res.x[i]),a))
        # Price every mask again; don't rely on the solver's rounded t.
        tv=max(sum(w[e] for e in U if pair[e]&m==pair[e])-
               sum(av[v] for v in range(12) if m>>v&1) for m in masks)
        gap=sum((4-p[e])*w[e]-max(0,w[e]) for e in U)-7*tv-3*sum(av)
        print("exact gap",str(gap),"t",str(tv),"a",list(map(str,av)),
              "w",[(e,str(w[e])) for e in U if w[e]])
        H=nx.Graph()
        H.add_nodes_from(range(12))
        n=12
        for i,(u,v) in enumerate(E):
            for L in (2*p[i],9-2*p[i]):
                nx.add_path(H,[u]+list(range(n,n+L-1))+[v])
                n+=L-1
        lift=nx.Graph()
        for u,v in H.edges():
            lift.add_edges_from([((u,0),(v,1)),((u,1),(v,0))])
        og=min(nx.shortest_path_length(lift,(u,0),(u,1)) for u in H)
        print("expansion vertices, edges, planar, odd girth",
              len(H),H.number_of_edges(),nx.check_planarity(H)[0],og)
```
