```python
from pathlib import Path
src = r'''
import itertools as it
import time
from collections import Counter
import numpy as np
from pysat.solvers import Solver
from pysat.formula import IDPool
from pysat.card import CardEnc

# Extend only the relative-interior-anchor test to rank seven.
n=7
P=[(x,y) for x in range(n+1) for y in range(n+1-x)]
I=[p for p in P if min(*p,n-sum(p))>0]
dirs=[(1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1)]
def plus(a,b): return a[0]+b[0],a[1]+b[1]
adj={p:{plus(p,d) for d in dirs}.intersection(P) for p in P}
edges=[]; rows=[]
for p in P:
    for q in sorted(adj[p]):
        opp=adj[p]&adj[q]
        if p<q and len(opp)==2:
            edges.append((p,q))
            rows.append([int(a==p or a==q)-int(a in opp) for a in P])
H=np.array(rows,dtype=np.int64)
D=H[:,[P.index(p) for p in I]]
m,k=D.shape
stars=[]
for p in I:
    e=[edges.index(tuple(sorted((p,plus(p,d))))) for d in dirs]
    pairs=[(e[0],e[3]),(e[4],e[1]),(e[2],e[5])]
    for a,b in pairs[1:]:
        assert np.array_equal(H[e[0]]-H[e[3]],H[a]-H[b])
    stars.append(pairs)

# Compile a small exact DFS, checking a rhombus as soon as its last
# interior coordinate is assigned. B bounds moves, not hive slacks.
def make_dfs():
    tests=[[] for _ in I]
    for i,row in enumerate(D):
        js=np.flatnonzero(row)
        if not len(js):continue
        expr=''.join(('+' if row[j]>0 else '-')+'v'+str(j) for j in js)
        tests[js[-1]].append('r[%d]%s>=0'%(i,expr))
    code=['def moves(r,B):','    vals=[0]+[v for a in range(1,B+1) for v in (a,-a)]']
    ind='    '
    for j in range(k):
        code.append(ind+'for v%d in vals:'%j);ind+='    '
        if tests[j]:code.append(ind+'if not ('+' and '.join(tests[j])+'):continue')
    v=','.join('v%d'%j for j in range(k))
    code.append(ind+'if any(('+v+')):yield ('+v+')')
    ns={};exec('\n'.join(code),ns);return ns['moves']
moves=make_dfs()
V=np.array(list(moves([1]*m,1)),dtype=np.int8)
Q=np.maximum(0,-(V@D.astype(np.int8).T))
assert Q.max()==1 and np.all(Q.sum(axis=1)>0)

def setup(cap=4):
    pool=IDPool(); sol=Solver(name="g4")
    def add(*c):sol.add_clause([int(l) for l in c])
    T=[[0]+[pool.id() for _ in range(cap)] for i in range(m)]
    for row in T:
        for a,b in zip(row[1:],row[2:]):add(-b,a)
    for pairs in stars:
        t={s:pool.id() for s in range(1-cap,cap+1)}
        for s in range(2-cap,cap+1):add(-t[s],t[s-1])
        for a,b in pairs:
            for u in range(cap+1):
                for j in range(cap):
                    add(*([-T[a][u]] if u else []),T[b][j+1],t[u-j])
                    add(*([-T[b][u]] if u else []),T[a][j+1],-t[j-u+1])
    # For a saturated kernel of dimension >=2 there exist two independent
    # reduced binary vectors: D_i*x=D_i*y=0 mod 2 on every tight row.
    def xor(a,b):
        c=pool.id()
        add(-a,-b,-c);add(a,b,-c);add(a,-b,c);add(-a,b,c)
        return c
    X=[pool.id() for _ in I];Y=[pool.id() for _ in I]
    for vec in (X,Y):
        for i,row in enumerate(D):
            lits=[vec[j] for j in np.flatnonzero(row)]
            if not lits:continue
            u=lits[0]
            for w in lits[1:]:u=xor(u,w)
            add(-u,T[i][1])
    guards=[]
    for j in np.argsort(Q.sum(axis=1),kind='stable')[:12000]:
        g=pool.id();guards.append(g)
        add(g,*(-T[i][1] for i in np.flatnonzero(Q[j])))
    for c in CardEnc.atmost(guards,2,vpool=pool).clauses:add(*c)
    print("rank, coordinates, rhombi, cheap moves, static guards:",
          n,k,m,len(V),len(guards),flush=True)
    return sol,T,X,Y

def rankcut(Z):
    basis={};keep=[]
    for i in Z:
        a=D[i].copy()%1009
        for j in sorted(basis):a=(a-a[j]*basis[j])%1009
        nz=np.flatnonzero(a)
        if len(nz):
            j=int(nz[0]);basis[j]=a*pow(int(a[j]),-1,1009)%1009
            keep.append(i)
            if len(keep)==k-1:return keep
    return None

def run(seconds=195):
    start=time.monotonic();cap=4
    sol,T,X,Y=setup(cap);stats=Counter()
    for a,b in it.combinations(range(k),2):
        # The unique row-reduced basis of a binary plane has these pivots.
        assumptions=[-x for x in X[:a]]+[X[a],-X[b]]+[-y for y in Y[:b]]+[Y[b]]
        while time.monotonic()-start<seconds:
            sol.conf_budget(30000)
            ret=sol.solve_limited(assumptions=assumptions)
            if ret is False:
                stats['UNSAT pivot pairs']+=1;break
            if ret is None:
                stats['conflict-budget continuations']+=1;continue
            model=set(sol.get_model())
            r=np.array([sum(t in model for t in row[1:]) for row in T],dtype=np.int64)
            cut=rankcut(np.flatnonzero(r==0))
            if cut is not None:
                sol.add_clause([T[i][1] for i in cut]);stats['rank cuts']+=1;continue
            for B in (1,2,3,4):
                f=list(it.islice(moves(r.tolist(),B),3))
                if len(f)==3:break
            if len(f)<3:
                print("unresolved relaxation: pivots",a,b,"clipped slacks",r.tolist(),
                      "moves in [-4,4]",f,dict(stats),flush=True);return
            q=np.maximum(0,-np.array(f)@D.T).max(axis=0)
            assert np.all(q<=r) and len(set(f))==3
            sol.add_clause([-T[i][int(q[i])] for i in np.flatnonzero(q)])
            stats['three-move cuts']+=1
        else:
            print("time budget only; pending pivots",a,b,dict(stats),flush=True);return
    print("EXACT UNSAT, rank 7 lineality >=2 with at most three unit hives",
          dict(stats),flush=True)
if __name__=="__main__":run()
'''
p=Path("ktt_anchor_rank7_plane.py")
if p.exists():
    assert p.read_text()==src
else:
    with p.open("x") as f:f.write(src)
exec(compile(src,str(p),"exec"))
```
