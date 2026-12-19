```python
from itertools import combinations
from collections import Counter
import networkx as nx
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

R = (1, 1, 2, 3)
def cycle(v):
    return list(zip(v, v[1:]+v[:1]))

def prism(last):
    rows = ['13524','02345','01345','01425','01235',last]
    E = sum((cycle(list(range(5*i,5*i+5))) for i in range(6)), [])
    blocks = []
    for i,j in combinations(range(6),2):
        a,b = 5*i+rows[i].index(str(j)),5*j+rows[j].index(str(i))
        if {i,j}<={0,3,4} or {i,j}<={1,2,5}:
            h=30+6*len(blocks)
            E += cycle([h,h+1,h+2])+cycle([h+3,h+4,h+5])
            E += [(a,h),(h+3,b),(h+1,h+4),(h+2,h+5)]
            blocks.append(((i,j),list(range(h,h+6))))
        else:
            E.append((a,b))
    return E,blocks

def sharp(theta):
    rows=['02413','03124','02314','01234','01234','01234']
    mult={(0,4):2,(1,3):2,(1,5):2,(2,4):2,(0,5):3,(2,3):3,(1,4):1}
    nb=[[] for i in rows]
    for (i,j),m in mult.items():
        nb[i].extend((j,k) for k in range(m))
        nb[j].extend((i,k) for k in range(m))
    L={(i,j,k):(5*i+sorted(nb[i]).index((j,k)),5*j+sorted(nb[j]).index((i,k)))
       for (i,j),m in mult.items() for k in range(m)}
    ids=range(1,5) if theta else range(6)
    E=sum((cycle([5*i+int(k) for k in rows[i]]) for i in ids),[])
    if theta:
        for i,s in [(0,30),(5,32)]:
            t=s+1; u,v,w,y,z=range(5*i,5*i+5)
            E += [(s,u),(u,t),(s,v),(v,w),(w,t),(s,y),(y,z),(z,t)]
        f=lambda v:25+(1,0,4,3,2)[v-25] if v>=25 else v
        E += [(f(a),f(b)) for a,b in L.values()]
    else:
        cap=cycle([0,3,9,2,1,8])+cycle([4,7,12])+cycle([5,6,13])+[(0,10),(2,10),(10,11),(4,11),(5,11),(6,7),(12,13)]
        for (i,j),h in [((0,5),30),((2,3),44)]:
            E += [(h+a,h+b) for a,b in cap]
            ends=L.pop((i,j,0))+L.pop((i,j,2))
            E += list(zip(ends,[h+d for d in (1,3,9,8)]))
        E+=list(L.values())
    return E,[v for i in ids for v in range(5*i,5*i+5)]

def lit(v,c): return 4*v+c+1
def instance(E):
    G=nx.Graph(E); n=len(G)
    assert set(G)==set(range(n)) and len(G.edges)==len(E) and nx.is_connected(G)
    assert all(d==3 for _,d in G.degree())
    D=dict(nx.all_pairs_shortest_path_length(G))
    clauses=[]
    for v in G:
        xs=[lit(v,c) for c in range(4)]
        clauses.append(xs)
        clauses.extend([-a,-b] for a,b in combinations(xs,2))
    for u,v in combinations(range(n),2):
        clauses.extend([-lit(u,c),-lit(v,c)] for c,r in enumerate(R) if D[u][v]<=r)
    return n,D,clauses
def check(s,n,D):
    pos=set(s.get_model())
    x=[next(c for c in range(4) if lit(v,c) in pos) for v in range(n)]
    mins=tuple(min((D[u][v] for u,v in combinations(range(n),2) if x[u]==x[v]==c),default=n)
               for c in range(4))
    assert all(m>r for m,r in zip(mins,R))
    return x,''.join(map(str,x)),mins

for last in ('01234','01324'):
    E,blocks=prism(last);n,D,C=instance(E)
    for i,(_,block) in enumerate(blocks):
        flag=4*n+i+1
        C.append([-flag]+[lit(v,3) for v in block])
        C.extend([-lit(v,3),flag] for v in block)
    hist=Counter();minimal=[];w=None
    with Solver(name='g4',bootstrap_with=C) as s:
        for k in range(7):
            for J in combinations(range(6),k):
                if s.solve(assumptions=[(4*n+i+1)*(1 if i in J else -1) for i in range(6)]):
                    hist[k]+=1
                    if k==min(hist):
                        minimal.append([blocks[i][0] for i in J])
                        if w is None:
                            x,st,ds=check(s,n,D);w=(st,ds)
    print("prism",last,"feasible exact B-supports by size",sorted(hist.items()),
          "minimum supports",minimal,"first minimum witness",w,flush=True)

for th in (True,False):
    E,core=sharp(th);n,D,C=instance(E)
    H=[lit(v,c) for v in core for c in (2,3)]
    for k in range(len(core)//5,2*len(core)//5+1):
        bound=CardEnc.atmost(H,bound=k,top_id=4*n,encoding=EncType.seqcounter)
        with Solver(name='g4',bootstrap_with=C+bound.clauses) as s:
            if s.solve():
                x,st,ds=check(s,n,D)
                assert sum(x[v]>=2 for v in core)==k
                print("theta" if th else "cap","projection minimizer: min core hits",k,
                      "full witness",st,"class minima",ds,flush=True)
                break
    if th:
        joint=Counter()
        with Solver(name='g4',bootstrap_with=C) as s:
            while s.solve():
                M=set(s.get_model())
                xs=[next(c for c in range(4) if lit(v,c) in M) for v in core]
                joint[sum(c>=2 for c in xs)]+=1
                s.add_clause([-lit(v,c) for v,c in zip(core,xs)])
        print("theta independent projected SAT count by #core hits",sorted(joint.items()),
              "total",sum(joint.values()),flush=True)
```
