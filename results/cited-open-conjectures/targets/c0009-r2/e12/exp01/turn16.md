```python
from itertools import combinations
from time import monotonic
import networkx as nx
from pysat.solvers import Solver

# Seven-vertex remainder, e=195. Search orders of the reconstructed graphs
# using ranks on directed RED EDGES, rather than ranks on position intervals.
# A traversal starting x,y can continue y,z exactly when z lies between
# x and y and yz is red. All such continuations must decrease the edge rank.
rows = [
    ("GhI[aS",(5,5,5,5,2,2,6,2)), ("GhI[aS",(5,5,5,5,2,3,5,2)),
    ("GhI[aS",(5,5,5,4,3,6,2,2)), ("GhI[aS",(5,5,5,2,5,6,2,2)),
    ("GhI[aS",(5,5,5,3,4,6,2,2)), ("GhI[aS",(5,5,5,5,2,4,4,2)),
    ("GiKc[g",(5,5,2,5,5,2,6,2)), ("GiKc[g",(5,5,4,3,5,2,6,2)),
    ("GiKc[g",(5,5,3,4,5,2,6,2))
]

def build(G, wt):
    typ = [k for k in G for _ in range(wt[k])]
    assert len(typ)==32 and sum(wt[i]*wt[j] for i,j in G.edges)==195
    cl=[[1]]
    nv=1
    def var():
        nonlocal nv
        nv+=1
        return nv
    def add(*ls):
        if 1 in ls: return
        s=set(ls)-{-1}
        if not any(-a in s for a in s): cl.append(sorted(s))
    def red(i,j): return i!=j and not G.has_edge(typ[i],typ[j])
    O=[[ -1]*32 for _ in typ]
    for i,j in combinations(range(32),2):
        O[i][j]=1 if typ[i]==typ[j] else var()
        O[j][i]=-O[i][j]
    for i,j,k in combinations(range(32),3):
        add(-O[i][j],-O[j][k],O[i][k])
        add(O[i][j],O[j][k],-O[i][k])
    # Either orientation is legal. Use a comparison between two whole
    # twin classes' middle copies (both have odd sizes).
    odd=[t for t in G if wt[t]%2]
    if len(odd)>=2:
        x,y=[typ.index(t)+wt[t]//2 for t in odd[:2]]
        add(O[x][y])

    R={}
    for i in range(32):
        for j in range(32):
            if red(i,j):
                r=[1,1,1]+[var() for _ in range(3,14)]+[-1]
                R[i,j]=r
                for k in range(4,14): add(-r[k],r[k-1])
    for (x,y),r in R.items():
        for z in range(32):
            if z==x or (y,z) not in R: continue
            q=R[y,z]
            a,b=O[x][z],O[z][y]
            # z is between x and y iff these comparison signs agree.
            if a==-b: continue
            if a==b: between=1
            elif a==1: between=b
            elif b==1: between=a
            elif a==-1: between=-b
            elif b==-1: between=-a
            else:
                between=var()
                add(-a,-b,between); add(a,b,between)
                add(-between,-a,b); add(-between,a,-b)
            for k in range(2,14): add(-between,-q[k],r[k+1])

    # Make the ranks forced by EVERY large red clique visible at once.
    # pos[x][k] means x is at ordinal >=k within this clique. Pairwise
    # strict order of h members in h slots forces the exact ordinals.
    redQ=nx.complement(G)
    for K in nx.find_cliques(redQ):
        V=[i for i in range(32) if typ[i] in K]
        h=len(V)
        if h<9: continue
        pos={}
        for x in V:
            lo=sum(typ[v]==typ[x] and v<x for v in V)
            hi=h-1-sum(typ[v]==typ[x] and v>x for v in V)
            pos[x]=[1 if k<=lo else -1 if k>hi else var() for k in range(h+1)]
            for k in range(1,h): add(-pos[x][k],pos[x][k-1])
        for x in V:
            for y in V:
                if x==y: continue
                p,q=pos[x],pos[y]
                for k in range(h): add(-O[x][y],-p[k],q[k+1])
                for a in range(h-1):
                    for b in range(a+1,h):
                        # If x is at or before a, y at or after b, all
                        # intervening clique members give an inward tail.
                        add(p[a+1],-q[b],R[x,y][b-a+1])
                        add(p[a+1],-q[b],R[y,x][b-a+1])
                        # If x<y lie inside [a,b], prepend alternating
                        # unused clique members outside that interval.
                        right=h-1-b
                        for r,extra in ((R[x,y],min(2*right,2*a+1)),
                                        (R[y,x],min(2*a,2*right+1))):
                            if extra:
                                add(-O[x][y],-p[a],q[b+1],-r[14-extra])
    return cl,nv,O,typ

def certify(G,wt,w):
    assert [w.count(i) for i in G]==list(wt)
    blue=lambda i,j: G.has_edge(w[i],w[j])
    L=[[1]*32 for _ in w]; R=[[1]*32 for _ in w]
    for j in range(32):
        for i in range(j-1,-1,-1):
            x,y=R[i][j-1],L[i+1][j]
            L[i][j],R[i][j]=(y,x) if blue(i,j) else (max(y,x+1),max(x,y+1))
    ranks=max(map(max,L)),max(map(max,R))
    tri=sum(blue(i,j) and blue(i,k) and blue(j,k) for i,j,k in combinations(range(32),3))
    mask=sum(int(blue(i,j))<<k for k,(i,j) in enumerate(combinations(range(32),2)))
    assert mask.bit_count()==195 and max(ranks)<=13 and tri==0
    print("COUNTEREXAMPLE word",w,"ordered blue mask",hex(mask),
          "maximum greatest-/least-first ranks",ranks,"blue triangles",tri,flush=True)

start=monotonic(); exhausted=[1]; pending=[]
for ii,no in enumerate((7,4,8,2,3,5,6,9)):
    if monotonic()-start>252: break
    g6,wt=rows[no-1]
    G=nx.from_graph6_bytes(g6.encode())
    cl,nv,O,typ=build(G,wt)
    deadline=monotonic()+max(2,(252-(monotonic()-start))/(8-ii))
    result=None
    with Solver(name='cadical195',bootstrap_with=cl) as sol:
        while monotonic()<deadline and result is None:
            sol.conf_budget(18000)
            result=sol.solve_limited()
        if result is True:
            m=set(sol.get_model())
            order=sorted(range(32),key=lambda j:sum(O[i][j] in m for i in range(32)))
            assert all(O[x][y] in m for x,y in combinations(order,2))
            certify(G,wt,[typ[v] for v in order])
        print("195-edge graph",no,"vars",nv,"clauses",len(cl),
              "UNSAT" if result is False else "WITNESS" if result is True else "CUTOFF",
              "conflicts",sol.accum_stats()['conflicts'],"elapsed",
              round(monotonic()-start,1),flush=True)
    if result is True: break
    (exhausted if result is False else pending).append(no)
print("seven-remainder e=195 order exhaustion:",sorted(exhausted),
      "partial:",sorted(pending),"unstarted:",sorted(set(range(1,10))-set(exhausted+pending)))
```
