```python
from itertools import combinations
from time import monotonic
import networkx as nx
from pysat.solvers import Solver

# Seven-vertex remainder, e=195. Strengthen the directed-edge ordering
# search by locating EVERY vertex in the order of EACH large red clique.
# For an exterior x and a clique member y, a red xy has an inward tail
# using the clique between x and y. The reverse directed edge yx has
# an outward extension alternating clique vertices outside that interval.
graphs = {
    2: ("GhI[aS",(5,5,5,5,2,3,5,2)),
    6: ("GhI[aS",(5,5,5,5,2,4,4,2)),
    7: ("GiKc[g",(5,5,2,5,5,2,6,2)),
    8: ("GiKc[g",(5,5,4,3,5,2,6,2)),
    9: ("GiKc[g",(5,5,3,4,5,2,6,2)),
}
n=32
tr=[i//2 if i%2==0 else 13-i//2 for i in range(14)]
paths=[list(zip(p,p[1:])) for p in (tr,[13-j for j in tr])]

def build(G,wt):
    typ=[i for i in G for _ in range(wt[i])]
    assert len(typ)==32 and sum(wt[i]*wt[j] for i,j in G.edges)==195
    cl=[[1]]; nv=1
    def var():
        nonlocal nv
        nv+=1
        return nv
    def add(*ls):
        if 1 in ls:return
        t=[x for x in ls if x!=-1]
        if not any(-x in t for x in t):cl.append(t)
    O=[[-1]*n for _ in typ]
    for i,j in combinations(range(n),2):
        O[i][j]=1 if typ[i]==typ[j] else var()
        O[j][i]=-O[i][j]
    for i,j,k in combinations(range(n),3):
        add(-O[i][j],-O[j][k],O[i][k])
        add(O[i][j],O[j][k],-O[i][k])
    odd=[typ.index(i)+wt[i]//2 for i in G if wt[i]%2]
    if len(odd)>1:add(O[odd[0]][odd[1]])
    R={}
    for x in range(n):
        for y in range(n):
            if x!=y and not G.has_edge(typ[x],typ[y]):
                a=[1,1,1]+[var() for _ in range(11)]+[-1]
                R[x,y]=a
                for j in range(4,14):add(-a[j],a[j-1])
    for (x,y),r in R.items():
        for z in range(n):
            if z==x or (y,z) not in R:continue
            a,b=O[x][z],O[z][y]
            if a==-b:continue
            if a==b:t=1
            elif abs(a)==1:t=a*b
            elif abs(b)==1:t=a*b
            else:
                t=var()
                add(-a,-b,t);add(a,b,t);add(-t,-a,b);add(-t,a,-b)
            s=R[y,z]
            for j in range(2,14):add(-t,-s[j],r[j+1])

    # The complete comparison order forces ordinal p[x]=#clique members
    # strictly before x; domain consists of 0..h for an exterior vertex.
    for K in nx.find_cliques(nx.complement(G)):
        V=[i for i in range(n) if typ[i] in K]
        h=len(V)
        if h<9:continue
        X=[i for i in range(n) if typ[i] not in K]
        p={}
        for x in V+X:
            lo=sum(typ[v]==typ[x] and v<x for v in V)
            hi=h-(x in V)-sum(typ[v]==typ[x] and v>x for v in V)
            r=[1 if j<=lo else -1 if j>hi else var() for j in range(h+2)]
            for j in range(1,hi+1):add(-r[j],r[j-1])
            p[x]=r
        for y in V:
            for x in range(n):
                if x==y:continue
                for j in range(h+1):
                    add(-O[y][x],-p[y][j],p[x][j+1])
                    if x in X:add(-O[x][y],-p[x][j],p[y][j])
        for x in X:
            for y in X:
                if x<y and typ[x]==typ[y]:
                    for j in range(1,h+1):add(-p[x][j],p[y][j])
        for x,y in combinations(V,2):
            for i,j in ((x,y),(y,x)):
                for a in range(h-1):
                    for b in range(a+1,h):
                        add(p[i][a+1],-p[j][b],R[i,j][b-a+1])
                        add(p[i][a+1],-p[j][b],R[j,i][b-a+1])
                        for r,e in ((R[i,j],min(2*(h-1-b),2*a+1)),
                                    (R[j,i],min(2*a,2*(h-1-b)+1))):
                            if e:add(-O[i][j],-p[i][a],p[j][b+1],-r[14-e])
        for x in X:
            for y in V:
                if (x,y) not in R:continue
                g,ord_y=p[x],p[y]
                for b in range(h):
                    for a in range(b+1):
                        # x<y, gap(x)<=a and ordinal(y)>=b.
                        add(g[a+1],-ord_y[b],R[x,y][2+b-a])
                        # x<y, gap(x)>=a and ordinal(y)<=b.
                        e=min(2*a,2*(h-1-b)+1)
                        if e:add(-O[x][y],-g[a],ord_y[b+1],-R[y,x][14-e])
                    for a in range(b+1,h+1):
                        # y<x, gap(x)>=a and ordinal(y)<=b.
                        add(-g[a],ord_y[b+1],R[x,y][1+a-b])
                        # y<x, gap(x)<=a and ordinal(y)>=b.
                        e=min(2*(h-a),2*b+1)
                        if e:add(-O[y][x],g[a+1],-ord_y[b],-R[y,x][14-e])

        if h not in (12,13):continue
        slot={}
        for t in set(typ[x] for x in X):
            slot[t]=[var() for _ in range(h)]
            for y in V:
                for j,s in enumerate(slot[t]):
                    add(-p[y][j],p[y][j+1],s if G.has_edge(t,typ[y]) else -s)
        if h==13:
            for x in X:
                for g in range(14):
                    w=list(range(g))+[-1]+list(range(g,h))
                    for path in paths:
                        contacts=[slot[typ[x]][max(w[i],w[j])] for i,j in path if min(w[i],w[j])<0]
                        add(-p[x][g],p[x][g+1],*contacts)
        else:
            for x,y in combinations(X,2):
                if typ[x]!=typ[y]:continue
                for a in range(h+1):
                    for b in range(a,h+1):
                        w=list(range(a))+[-1]+list(range(a,b))+[-1]+list(range(b,h))
                        for path in paths:
                            contacts={slot[typ[x]][max(w[i],w[j])] for i,j in path
                                      if min(w[i],w[j])<0<=max(w[i],w[j])}
                            add(-p[x][a],p[x][a+1],-p[y][b],p[y][b+1],*sorted(contacts))
    return cl,nv,O,typ

def certify(G,w):
    blue=lambda i,j:G.has_edge(w[i],w[j])
    mask=sum(int(blue(i,j))<<k for k,(i,j) in enumerate(combinations(range(32),2)))
    L=[[1]*32 for _ in w];R=[[1]*32 for _ in w]
    for j in range(32):
        for i in range(j-1,-1,-1):
            x,y=R[i][j-1],L[i+1][j]
            L[i][j],R[i][j]=(y,x) if blue(i,j) else (max(y,x+1),max(x,y+1))
    ranks=max(map(max,L)),max(map(max,R))
    tri=sum(blue(i,j) and blue(i,k) and blue(j,k) for i,j,k in combinations(range(32),3))
    assert mask.bit_count()==195 and max(ranks)<=13 and tri==0
    print("COUNTEREXAMPLE ordered blue mask",hex(mask),"word",w,
          "greatest-/least-first ranks",ranks,"blue triangles",tri,flush=True)

t0=monotonic(); exhausted=[1,3,4,5]; pending=[]
for ii,no in enumerate((7,8,9,2,6)):
    g6,wt=graphs[no]
    G=nx.from_graph6_bytes(g6.encode())
    cl,nv,O,typ=build(G,wt)
    deadline=monotonic()+max(2,(260-(monotonic()-t0))/(5-ii))
    result=None
    with Solver(name='cadical195',bootstrap_with=cl) as sol:
        del cl
        while monotonic()<deadline and result is None:
            sol.conf_budget(6000)
            result=sol.solve_limited()
        if result is True:
            m=set(sol.get_model())
            order=sorted(range(32),key=lambda j:sum(O[i][j] in m for i in range(32)))
            assert all(O[x][y] in m for x,y in combinations(order,2))
            certify(G,[typ[x] for x in order])
        print("195-edge graph",no,"vars",nv,"UNSAT" if result is False else
              "WITNESS" if result is True else "CUTOFF","conflicts",sol.accum_stats()['conflicts'],
              "elapsed",round(monotonic()-t0,1),flush=True)
    if result is True:break
    (exhausted if result is False else pending).append(no)
print("seven-remainder e=195 exhausted",sorted(exhausted),"partial",sorted(pending),flush=True)
```
