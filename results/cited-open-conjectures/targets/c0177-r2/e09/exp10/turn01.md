```python
import itertools as it, tempfile, pathlib, shutil
import numpy as np
import networkx as nx
from collections import Counter
from functools import lru_cache
from pysat.solvers import Solver

work = pathlib.Path(tempfile.mkdtemp(prefix="fourport-"))
lib = r'''
import itertools as it
import networkx as nx
from pysat.solvers import Solver
R = (1,1,2,3)
CP = (1,3,8,9)
C = nx.Graph()
for cyc in [(0,3,9,2,1,8),(4,7,12),(5,6,13)]:
    nx.add_cycle(C,cyc)
C.add_edges_from([(0,10),(2,10),(10,11),(4,11),(5,11),(6,7),(12,13)])
assert sorted(v for v,d in C.degree if d==2)==sorted(CP)
def pent(step):
    g=nx.Graph()
    g.add_edges_from((j,(j+step)%5) for j in range(5))
    return g
def distances(g):
    return dict(nx.all_pairs_shortest_path_length(g))
def enumerate_piece(g, ports):
    D=distances(g)
    n=len(g)
    order=sorted(range(n),key=lambda u:-g.degree[u])
    x=[-1]*n
    forbid=[[tuple(v for v in order[:j] if D[u][v]<=r) for r in R]
            for j,u in enumerate(order)]
    def walk(j):
        if j==n:
            prof=tuple(tuple(min([r]+[D[u][v] for v in range(n) if x[v]==c])
                             for c,r in enumerate(R)) for u in ports)
            yield tuple(x),prof
            return
        u=order[j]
        for c in range(4):
            if all(x[v]!=c for v in forbid[j][c]):
                x[u]=c
                yield from walk(j+1)
        x[u]=-1
    return list(walk(0))
def graphP(sig):
    g=nx.Graph()
    for i,d in enumerate((1,1,2,2)):
        g.add_edges_from((5*i+a,5*i+b) for a,b in pent(d).edges)
    for j,s in enumerate(sig):
        h=20+14*j
        g.add_edges_from((h+a,h+b) for a,b in C.edges)
        g.add_edges_from((5*i+j,h+CP[s[i]]) for i in range(4))
    return g
def sat(g,forced=()):
    n=len(g)
    assert set(g)==set(range(n)) and nx.is_connected(g) and set(dict(g.degree).values())=={3}
    D=distances(g)
    def lit(u,c): return 1+4*u+c
    cnf=[]
    for u in range(n):
        cnf.append([lit(u,c) for c in range(4)])
        cnf.extend([-lit(u,c),-lit(u,d)] for c,d in it.combinations(range(4),2))
        for v in range(u):
            cnf.extend([-lit(u,c),-lit(v,c)] for c,r in enumerate(R) if D[u][v]<=r)
    with Solver(name='g4',bootstrap_with=cnf) as s:
        if not s.solve(assumptions=[lit(u,c) for u,c in forced]): return None
        pos=set(s.get_model())
    x=[next(c for c in range(4) if lit(u,c) in pos) for u in range(n)]
    mins=tuple(min((D[u][v] for u,v in it.combinations(range(n),2) if x[u]==x[v]==c),
                   default=n) for c in range(4))
    assert all(a>b for a,b in zip(mins,R))
    return ''.join(map(str,x)),mins
'''
(work/'pieces.py').write_text(lib)
exec(lib)
print("workspace",work,"compiler",shutil.which("g++"),flush=True)

caps=enumerate_piece(C,CP)
pens=[enumerate_piece(pent(d),range(5)) for d in (1,1,2,2)]
print("local labelled counts",len(caps),list(map(len,pens)),
      "distinct cap profiles",len({p for _,p in caps}),flush=True)
# Count complete joint pentagon assignments in the stratum with no B on the
# four pentagons. Cap colourings, including B on cap ports, are unrestricted.
pens=[[z for z in row if 3 not in z[0]] for row in pens]
types=sorted({t for row in pens for _,p in row for t in p})
tidx={t:i for i,t in enumerate(types)}
pt=np.array([[[tidx[t] for t in p] for _,p in row] for row in pens],dtype=np.int16)
caprows=list({(p,tuple(k for k,u in enumerate(CP) if x[u]==3)) for x,p in caps})
assert all(len(b)<=1 for _,b in caprows)
groups=[0]*5
ok=[[0]*len(types) for _ in CP]
for z,(p,b) in enumerate(caprows):
    groups[b[0]+1 if b else 0]|=1<<z
    for k in range(4):
        for h,t in enumerate(types):
            if all(a+1+v>r for a,v,r in zip(p[k],t,R)):
                ok[k][h]|=1<<z
lut=np.zeros((len(types),)*4,dtype=np.uint8)
for key in np.ndindex(lut.shape):
    mask=ok[0][key[0]] & ok[1][key[1]] & ok[2][key[2]] & ok[3][key[3]]
    lut[key]=1 if mask & groups[0] else sum(1<<j for j in range(1,5) if mask & groups[j])
# Option 1 denotes a cap with no B on its ports: it dominates any other
# option for the same inputs. Other bits denote the possible single B port.
V=np.array(list(it.product(*[range(len(row)) for row in pens])),dtype=np.int16).T
perms=list(it.permutations(range(4)))
fixed=[tuple((i+j)%4 for i in range(4)) for j in range(3)]
def column(j,s):
    inv=np.argsort(s)
    val=lut[tuple(pt[i,V[i],j] for i in inv)]
    trans=np.array([(z&1)|sum(1<<(i+1) for i in range(4) if z&(1<<(s[i]+1)))
                    for z in range(32)],dtype=np.uint32)
    return trans[val]
cols=[[column(j,s) for s in ([fixed[j]] if j<3 else perms)] for j in range(5)]
@lru_cache(None)
def feas(key):
    opts=[(key>>(5*j))&31 for j in range(5)]
    if not all(opts): return False
    todo=sorted((j for j in range(5) if opts[j]!=1),key=lambda j:opts[j].bit_count())
    used=[0]*4
    def visit(k):
        if k==len(todo): return True
        j=todo[k]
        for i,d in enumerate((1,1,2,2)):
            if not (opts[j]&(2<<i)): continue
            if used[i]&((1<<((j-d)%5))|(1<<((j+d)%5))): continue
            used[i]^=1<<j
            if visit(k+1): return True
            used[i]^=1<<j
        return False
    return visit(0)
base=cols[0][0]|(cols[1][0]<<5)|(cols[2][0]<<10)
hist=Counter()
minimum=None
unrestricted=[]
for a,b in it.product(range(24),repeat=2):
    key=base|(cols[3][a]<<15)|(cols[4][b]<<20)
    vals,counts=np.unique(key,return_counts=True)
    passing=[(int(z),int(n)) for z,n in zip(vals,counts) if feas(int(z))]
    count=sum(n for _,n in passing)
    hist[count]+=1
    if minimum is None or count<minimum[0]:
        k=int(np.flatnonzero(key==passing[0][0])[0]) if passing else None
        minimum=(count,a,b,None if k is None else V[:,k].tolist())
    if count==0: unrestricted.append((a,b))
print("pentagon wirings",sum(hist.values()),"tuples per wiring",V.shape[1],
      "min/max/sum",min(hist),max(hist),sum(n*f for n,f in hist.items()),
      "frequency at min",hist[min(hist)],"restricted-empty",len(unrestricted),flush=True)
m,a,b,ids=minimum
sig=fixed+[perms[a],perms[b]]
force=[] if ids is None else [(5*i+j,pens[i][ids[i]][0][j]) for i in range(4) for j in range(5)]
print("minimizing sigmas",sig,"intact witness",sat(graphP(sig),force),flush=True)
bad=[]
for a,b in unrestricted:
    if sat(graphP(fixed+[perms[a],perms[b]])) is None:
        bad.append((perms[a],perms[b]))
print("unrestricted UNSAT wirings",bad,flush=True)
```
