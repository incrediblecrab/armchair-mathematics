```python
from itertools import combinations, permutations
from collections import defaultdict
from time import monotonic
import numpy as np
import networkx as nx
from scipy.optimize import Bounds, LinearConstraint, milp
from pysat.card import ITotalizer
from pysat.solvers import Solver

# At q=27, length 256 suffices for ALL larger powers if exhaustive:
# q=27t, c=floor(m/t) <= 26, sum c >= ceil(270-15+10/t) >= 256.
start = monotonic()
E = list(combinations(range(6),2))
ei = {e:i for i,e in enumerate(E)}
V = np.array([[int(v in e) for e in E] for v in range(6)],int)
P = np.array([[ei[tuple(sorted((p[i],p[j])))] for i,j in E]
              for p in permutations(range(6))])
G = []
for g in nx.graph_atlas_g():
    if len(g)==6:
        G.append(np.array([int(g.has_edge(*e)) for e in E],dtype=np.uint8))

# Build exact factors from sums of smaller factors with identical h.
groups = defaultdict(list)
for es in combinations(range(15),5):
    u = np.zeros(15,np.uint8)
    u[list(es)] = 1
    groups[tuple(V@u)].append(u)
pool = set()
for rows in groups.values():
    for i,x in enumerate(rows):
        for y in rows[:i]:
            if np.any(x&y):
                continue
            for a in (1,3,6,9,12,13,14,15,18,21,24,26):
                pool.add((a*x+(27-a)*y).tobytes())

even = defaultdict(list)
for es in combinations(range(15),10):
    u = np.zeros(15,np.uint8)
    u[list(es)] = 1
    d = V@u
    if not np.any(d%2):
        even[tuple(d//2)].append(u)
ir = [i for i,e in enumerate(E) if 5 not in e]
ou = [i for i,e in enumerate(E) if 5 in e]
a = np.zeros((3**10,15),np.int16)
a[:,ir] = (np.arange(3**10)[:,None]//(3**np.arange(10)))%3
a[:,ou] = (-(a@V[:5].T))%3
for z in a[a.sum(1)==15].astype(np.uint8):
    d = V@z
    assert not np.any(d%3)
    pool.add((9*z).tobytes())
    for y in even[tuple(d//3)]:
        for i,j in ((12,1),(9,3),(6,5),(3,7)):
            pool.add((i*y+j*z).tobytes())
def matrix(keys):
    return np.frombuffer(b''.join(keys),np.uint8).reshape(-1,15)
static = matrix(pool)
assert np.all(static.sum(1)==135) and not np.any((static@V.T)%27)
del pool
print("exact seed factors",len(static),flush=True)

# Partition by the graph of capacities >=14. Each of the 156 cells
# represents all its relabelings. UNSAT is needed only within the cell.
threshold=14
cells=[]
for g in G:
    lo=threshold*g.astype(int)
    hi=13+13*g.astype(int)
    if hi.sum()<256:
        continue
    idx=np.flatnonzero(np.all(static<=hi,axis=1))
    if np.any(np.all(static[idx]<=lo,axis=1)):
        continue
    cells.append((g,lo,hi,idx))
print("nontrivial cells at 256",len(cells),"high-edge histogram",
      {k:sum(int(a[0].sum())==k for a in cells) for k in range(16)},flush=True)

A=np.block([[V,-27*np.eye(6,dtype=int)],[np.ones((1,15),int),np.zeros((1,6),int)]])
con=LinearConstraint(A,[0]*6+[135],[0]*6+[135])
rng=np.random.default_rng(42)
def getfactor(m):
    r=milp(np.r_[rng.random(15),np.zeros(6)],integrality=np.ones(21),
           bounds=Bounds(np.zeros(21),np.r_[m,(V@m)//27]),constraints=con,
           options={'time_limit':1.})
    if r.x is None:
        return None
    x=np.rint(r.x[:15]).astype(int)
    assert np.all((0<=x)&(x<=m)) and x.sum()==135 and not np.any((V@x)%27)
    return x.astype(np.uint8)

# All negative results go through the exact integer cut test.
def cutcert(m):
    from itertools import product
    H=np.array([h for h in product(range(5),repeat=6) if sum(h)==10 and
                np.all(27*np.array(h)<=V@m)],int).reshape(-1,6)
    initial=len(H)
    used=[]
    for c in product(range(3),repeat=6):
        if not len(H):
            break
        a=np.array([int(k==1)-int(k==2) for k in c])
        w=sum(int(x)*(int(c[i]==2 and c[j]!=1)+int(c[j]==2 and c[i]!=1))
              for (i,j),x in zip(E,m))
        tau=np.zeros(len(H),int)
        sg=nx.Graph()
        sg.add_nodes_from(v for v in range(6) if c[v]==0)
        sg.add_edges_from(e for e,x in zip(E,m) if x and all(c[v]==0 for v in e))
        for K in nx.connected_components(sg):
            b=sum(int(x) for (i,j),x in zip(E,m)
                  if (i in K and c[j]==2) or (j in K and c[i]==2))
            tau+=(H[:,sorted(K)].sum(1)+b)%2
        ok=27*(H@a)+w>=tau
        if not np.all(ok):
            used.append((''.join(map(str,c)),int((~ok).sum())))
            H=H[ok]
    return initial,used,H

dynamic=[]
nr=0
def checkcell(g,lo,hi,idx,L,deadline):
    global nr
    if hi.sum()<L:
        return 'ok'
    # hi and lo are fixed inside a cell; unary variables represent only
    # their difference. An additional coarse total accelerates propagation.
    base=np.r_[0,np.cumsum(hi-lo)[:-1]]
    def X(i,k):
        return int(base[i]+k-lo[i])
    top=int((hi-lo).sum())
    s=Solver(name='cadical153')
    try:
        for i in range(15):
            for k in range(lo[i]+2,hi[i]+1):
                s.add_clause([-X(i,k),X(i,k-1)])
        for step in (1,3):
            lits=[-X(i,k) for i in range(15) for k in range(hi[i],lo[i],-step)
                  if k-step+1>lo[i]-step+1]
            # For step>1 count only COMPLETED deficit blocks, not started blocks.
            if step>1:
                lits=[-X(i,k) for i in range(15)
                      for k in range(hi[i]-step+1,lo[i],-step)]
            lim=int((hi.sum()-L)//step)
            if lim<len(lits):
                with ITotalizer(lits=lits,ubound=lim,top_id=top) as t:
                    s.append_formula(t.cnf.clauses)
                    s.add_clause([-t.rhs[lim]])
                    top=t.top_id
        # Lex leader constraints only for relabelings fixing the high-edge graph.
        aut=P[np.all(g[P]==g,axis=1)]
        for p in aut:
            diff=np.flatnonzero(p!=np.arange(15))
            if not len(diff):
                continue
            i=int(diff[0]); j=int(p[i])
            for k in range(lo[i]+1,hi[i]+1):
                s.add_clause([-X(j,k),X(i,k)])
        seen=set()
        def add(rows):
            rows=rows[np.all(rows<=hi,axis=1)]
            for row in np.unique(np.maximum(rows-lo,0).astype(np.uint8),axis=0):
                key=row.tobytes()
                if key not in seen:
                    seen.add(key)
                    s.add_clause([-int(base[i]+row[i]) for i in np.flatnonzero(row)])
        add(static[idx])
        for rows in dynamic:
            add(rows)
        while monotonic()<deadline:
            s.conf_budget(3000)
            ans=s.solve_limited()
            if ans is None:
                continue
            if not ans:
                return 'ok'
            model=set(s.get_model())
            m=lo+np.array([sum(X(i,k) in model for k in range(lo[i]+1,hi[i]+1))
                           for i in range(15)])
            assert m.sum()>=L
            x=getfactor(m)
            if x is None:
                count,cuts,H=cutcert(m)
                if not len(H):
                    print("EXACT BAD q=27",m.tolist(),"length",int(m.sum()),
                          "nonoverflow",count,"eliminating cuts",cuts,flush=True)
                    return 'bad'
                d=27*H[0]
                r=milp(np.zeros(15),integrality=np.ones(15),bounds=Bounds(np.zeros(15),m),
                       constraints=LinearConstraint(V,d,d))
                x=np.rint(r.x).astype(int)
                assert np.all(V@x==d) and np.all((0<=x)&(x<=m))
            rows=np.unique(x[P].astype(np.uint8),axis=0)
            dynamic.append(rows)
            add(rows)
            nr+=1
        return 'time'
    finally:
        s.delete()

# First the universal rounding threshold; don't let a single difficult
# graph consume the entire run. Revisit unresolved cells with more time.
cells.sort(key=lambda c:(int(c[0].sum()),c[0].tobytes()))
done=set()
hard=[]
for j,(g,lo,hi,idx) in enumerate(cells):
    if monotonic()-start>=190:
        break
    ans=checkcell(g,lo,hi,idx,256,min(start+190,monotonic()+1.3))
    if ans=='bad':
        break
    if ans=='ok':
        done.add(j)
    else:
        hard.append(j)
    if (j+1)%25==0:
        print("cells attempted, proved, factor orbits, seconds",j+1,len(done),nr,
              round(monotonic()-start,1),flush=True)
else:
    ans='ok'
if ans!='bad':
    todo=[j for j in range(len(cells)) if j not in done]
    for j in todo:
        if monotonic()-start>=233:
            break
        ans=checkcell(*cells[j],256,min(start+233,monotonic()+6))
        if ans=='ok':
            done.add(j)
        if ans=='bad':
            break
print("q=27 length >=256, resolved high-edge graph orbits",156-len(cells)+len(done),
      "/ 156; unresolved masks",
      [sum(int(v)<<i for i,v in enumerate(g)) for j,(g,*_) in enumerate(cells)
       if j not in done],"added factor orbits",nr,"seconds",round(monotonic()-start,1),
      flush=True)
```
