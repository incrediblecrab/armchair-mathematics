```python
from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import lcm
import time
import networkx as nx
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix, hstack, vstack
from pysat.solvers import Solver

start = time.monotonic()
core = [tuple(map(int,s.split())) for s in """
0 1 1 0 12;0 3 1 0 1;0 15 1 1 11;0 22 1 11 12;1 2 1 2 12;1 21 7 0 2;
2 3 1 1 2;2 4 1 3 12;2 5 1 1 3;3 16 1 0 4;3 17 1 2 4;4 6 1 5 12;
4 5 11 3 5;5 6 1 1 5;6 7 1 6 12;6 8 1 1 6;7 9 1 7 12;7 8 11 6 7;
8 9 1 1 7;9 10 1 1 12;10 11 1 1 18;10 24 1 12 18;11 12 1 1 17;
11 24 11 17 18;12 13 1 1 16;12 23 1 12 16;12 24 1 12 17;13 14 1 1 14;
13 23 11 14 16;14 15 1 1 13;14 22 1 12 13;14 23 1 12 14;15 30 7 11 13;
16 18 1 0 8;16 17 11 4 8;17 18 1 2 8;18 19 1 0 9;18 20 1 2 9;
19 21 1 0 10;19 20 11 9 10;20 21 1 2 10;22 25 1 11 15;22 26 1 13 15;
25 27 1 11 19;25 26 11 15 19;26 27 1 13 19;27 28 1 11 20;27 29 1 13 20;
28 30 1 11 21;28 29 11 20 21;29 30 1 13 21
""".strip().split(";")]
n = 31
m = len(core)
uv = [(u,v) for u,v,*_ in core]
L = tuple(r[2] for r in core)
K = nx.Graph(uv)
assert nx.check_planarity(K)[0] and len(set(uv))==m==51
ix = {e:i for i,e in enumerate(uv)}
adj = [[] for _ in range(n)]
for i,(u,v) in enumerate(uv):
    adj[u].append((v,i)); adj[v].append((u,i))
tight = set()
def walk(s,u,V,E,cost):
    for v,e in adj[u]:
        d = cost+L[e]
        if e in E or d>13: continue
        if v==s and d==13: tight.add(tuple(sorted((*E,e))))
        elif v>s and v not in V and d<13: walk(s,v,V|{v},(*E,e),d)
for s in range(n): walk(s,s,{s},(),0)
fac = [[i for i,r in enumerate(core) if f in r[3:]] for f in range(22)]
bits = [[i+1]+([m+i+1] if L[i]>=2 else []) for i in range(m)]
cnf = [[-z[1],z[0]] for z in bits if len(z)==2]
for row in fac:
    V = [v for i in row for v in bits[i]]
    cnf.extend([-a,-b,-c] for a,b,c in combinations(V,3))
    cnf.extend(V[:h]+V[h+1:] for h in range(len(V)))
cnf.extend([bits[i][0] for i in c] for c in sorted(tight))
pool = set()
with Solver(name="g4",bootstrap_with=cnf) as sat:
    while sat.solve():
        M = set(sat.get_model())
        pool.add(tuple(sum(b in M for b in z) for z in bits))
        sat.add_clause([-b if b in M else b for z in bits for b in z])
assert len(pool)==6458

# Close orbits under actual length-preserving automorphisms, including
# nonlocal ones. The quotient by the eight true-twin pairs has only 23 nodes.
twins = [(4,5),(7,8),(11,24),(13,23),(16,17),(19,20),(25,26),(28,29)]
blocks = [tuple([i]) for i in range(n) if all(i not in z for z in twins)]+twins
block = {v:i for i,z in enumerate(blocks) for v in z}
Q = nx.Graph()
for i,z in enumerate(blocks): Q.add_node(i,size=len(z))
for (u,v),d in zip(uv,L):
    a,b = block[u],block[v]
    if a!=b: Q.add_edge(a,b,length=d)
perms = []
def perm(mp):
    p = tuple(ix[tuple(sorted((mp.get(u,u),mp.get(v,v))))] for u,v in uv)
    assert tuple(L[i] for i in p)==L
    if p!=tuple(range(m)) and p not in perms: perms.append(p)
for a,b in twins: perm({a:b,b:a})
for f in nx.isomorphism.GraphMatcher(Q,Q,node_match=lambda a,b:a==b,edge_match=lambda a,b:a==b).isomorphisms_iter():
    perm({v:w for i,z in enumerate(blocks) for v,w in zip(z,blocks[f[i]])})
remaining = set(pool)
orbits = []
while remaining:
    x = min(remaining)
    remaining.remove(x)
    stack = [x]; size = 1
    while stack:
        z = stack.pop()
        for p in perms:
            t = tuple(z[i] for i in p)
            assert t in pool
            if t in remaining:
                remaining.remove(t); stack.append(t); size+=1
    orbits.append((x,size))
print("legal vectors, symmetry orbits, size histogram:",len(pool),len(orbits),
      sorted(Counter(size for _,size in orbits).items()),flush=True)

width,td = nx.approximation.treewidth_min_fill_in(K)
root = max(td,key=len)
tree = nx.bfs_tree(td,root)
bags = list(nx.topological_sort(tree))
bi = {b:i for i,b in enumerate(bags)}
pa = [-1 if b==root else bi[next(tree.predecessors(b))] for b in bags]
sep = [0 if j==0 else sum(1<<v for v in b & bags[pa[j]]) for j,b in enumerate(bags)]
masks = []
for b in bags:
    mm = [0]
    for v in sorted(b): mm += [a|(1<<v) for a in mm]
    masks.append(mm)
offs = np.cumsum([0]+[len(mm) for mm in masks])
nv = int(offs[-1])+1  # final coordinate is b/a, total color mass normalized to 1
def row(): return np.zeros(nv,dtype=np.int64)
def entries(j): return zip(range(offs[j],offs[j+1]),masks[j])
rows = [row()]
rows[0][:offs[1]]=1
for j in range(1,len(bags)):
    i,s = pa[j],sep[j]
    for k in sorted({a&s for a in masks[j]}):
        r = row()
        for z,sgn in ((j,1),(i,-1)):
            for h,a in entries(z):
                if a&s==k: r[h]=sgn
        rows.append(r)
own = [next(j for j,b in enumerate(bags) if v in b) for v in range(n)]
eo = [next(j for j,b in enumerate(bags) if u in b and v in b) for u,v in uv]
for v,j in enumerate(own):
    r = row(); r[-1]=-1
    for h,a in entries(j): r[h]=int(bool(a&(1<<v)))
    rows.append(r)
E = csr_matrix(np.stack(rows))
rhs = np.zeros(len(rows),dtype=np.int64); rhs[0]=1
Z = []
for j,(u,v) in zip(eo,uv):
    r = row(); z = (1<<u)|(1<<v)
    for h,a in entries(j): r[h]=int(a&z==z)
    Z.append(r)
Z = np.stack(Z)
obj = row(); obj[-1]=-1

def screen(d):
    # Nonempty positive excess can be maximized on entire chains.
    N = nx.DiGraph()
    N.add_nodes_from(("s","t"))
    for v in range(n): N.add_edge(v,"t",capacity=15)
    total=0
    for i,((u,v),h) in enumerate(zip(uv,d)):
        a=15-2*h
        if a>0:
            total+=a
            N.add_edge("s",i+n,capacity=a)
            for w in (u,v): N.add_edge(i+n,w,capacity=10000)
    return total-nx.minimum_cut_value(N,"s","t")

def odd_girth(d):
    # Contract each private chain in the parity double cover. Every odd cycle
    # visits at least one branch, so the minimum over branches is sufficient.
    N=2*n
    D=np.full((N,N),100000,dtype=np.int64)
    np.fill_diagonal(D,0)
    for (u,v),h in zip(uv,d):
        for p in (0,1):
            a=u+n*p; b=v+n*(p^(h%2))
            D[a,b]=D[b,a]=h
    for j in range(N): D=np.minimum(D,D[:,j,None]+D[None,j,:])
    return int(np.diag(D[:n,n:]).min())

def unit_alpha(d):
    # Condition on branch selections. Include the maximum number of private
    # chain vertices consistent with the chosen endpoints.
    dp=[[0]*len(mm) for mm in masks]
    for v,j in enumerate(own):
        for h,a in enumerate(masks[j]): dp[j][h]+=int(bool(a&(1<<v)))
    for (u,v),j,h in zip(uv,eo,d):
        for i,a in enumerate(masks[j]):
            ends=((a>>u)&1)+((a>>v)&1)
            dp[j][i]+=(-10000 if h==1 and ends==2 else max(0,(h-ends)//2))
    for j in range(len(bags)-1,0,-1):
        s=sep[j]; i=pa[j]; best={}
        for val,a in zip(dp[j],masks[j]):
            k=a&s
            if k not in best or val>best[k]: best[k]=val
        for h,a in enumerate(masks[i]): dp[i][h]+=best[a&s]
    return max(dp[0])

# For endpoint b-sets with overlap z, a length-2s path extends iff
# b-z<=s(a-2b); a length-(2s+1) path extends iff z<=s(a-2b).
# Thus this small LP is exact for all fractional colorings. A rational bag
# solution glues integrally after scaling, and each chain extends privately.
def intvec(v):
    f = [Fraction(float(t)).limit_denominator(100000) for t in v]
    den = lcm(*(q.denominator for q in f))
    assert den < 10**11
    return den,np.array([q.numerator*(den//q.denominator) for q in f],dtype=np.int64)
def price(d):
    h=np.array(d); s=h//2; odd=h%2
    ub=Z*(2*odd-1)[:,None]
    ub[:,-1]=2*s+1-odd
    r=row(); r[-1]=2
    U=csr_matrix(np.vstack((ub,r)))
    b=np.append(s,1)
    res=linprog(obj,A_ub=U,b_ub=b,A_eq=E,b_eq=rhs,method="highs-ds")
    if not res.success: raise RuntimeError(res.message)
    den,mu=intvec(res.x)
    assert min(mu)>=0 and np.array_equal(E@mu,den*rhs) and np.all(U@mu<=den*b)
    f=Fraction(den,int(mu[-1]))
    q,y=intvec(np.r_[res.eqlin.marginals,res.ineqlin.marginals])
    a,z=y[:len(rows)],y[len(rows):]
    assert np.max(z)<=0 and np.all(E.T@a+U.T@z<=q*obj)
    assert Fraction(int(rhs@a+b@z),q)==-1/f
    return f

hist,units,exs = Counter(),Counter(),Counter()
best = Fraction(0)
assert odd_girth(L)==13
for j,(x,size) in enumerate(orbits):
    d=tuple(a+b for a,b in zip(L,x))
    assert sum(x)==22 and odd_girth(d)==15
    ex=screen(d); exs[ex]+=size
    if ex<=0: continue
    unit=unit_alpha(d); units[unit]+=size
    val=price(d)
    hist[val]+=size
    best=max(best,val)
    if val>Fraction(13,6):
        print("STRICT LP CANDIDATE for independent-set certificate",x,val,flush=True)
        break
    if j%250==0: print("orbits priced",j+1,"seconds",round(time.monotonic()-start,1),flush=True)
    if time.monotonic()-start>258: break
print("checked orbits:",j+1,"vectors:",sum(exs.values()),"excess range:",(min(exs),max(exs)),
      "screen exclusions:",sum(v for e,v in exs.items() if e<=0))
print("unit A:",sorted(units.items()),"exact fractional chromatic numbers:",
      [(str(v),count) for v,count in sorted(hist.items())],
      "largest:",best,"gap:",Fraction(13,6)-best)
```
