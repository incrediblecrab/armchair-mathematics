```python
from itertools import combinations
from functools import lru_cache
from collections import Counter
import networkx as nx
from pysat.solvers import Solver

# All coordinates are on the infinite strip until the final projection.
# A contracted horizontal bridge is owned by its east-pointing port,
# and a contracted vertical bridge by its north-pointing port.
def cylinder(p,m,t):
    H,V=set(),set()
    for i,j in t:
        x,y=i%p,i//p
        z,b=j%p,j//p
        if x==z:
            H.add((x,max(y,b)))
        else:
            V.add((z if (x+1)%p==z else x,y))
    def q(x,y,k):
        if k==2 and ((x-1)%p,y) in H: return (x-1,y,0)
        if k==3 and (x%p,y-1) in V: return (x,y-1,1)
        return (x,y,k)
    def proj(u): return (u[0]%p,*u[1:])
    G=nx.Graph()
    inside=[set() for _ in range(p)]
    across=[set() for _ in range(p)]
    def edge(u,v):
        if u==v: return
        if u[0]>v[0]: u,v=v,u
        a,b=proj(u),proj(v)
        assert a!=b
        G.add_edge(a,b)
        if u[0]==v[0]:
            inside[a[0]].add((a,b))
        else:
            assert v[0]==u[0]+1
            across[a[0]].add((a,b))
    for x in range(p):
        for y in range(m+1):
            for k in range(4): edge(q(x,y,k),q(x,y,(k+1)%4))
            edge(q(x,y,0),q(x+1,y,2))
            if y<m: edge(q(x,y,1),q(x,y+1,3))
    i=t[0][0]
    x,y=i%p,i//p
    F=list(dict.fromkeys(map(proj,[q(x,y,0),q(x+1,y,2),q(x+1,y,1),
        q(x+1,y+1,3),q(x+1,y+1,2),q(x,y+1,0),q(x,y+1,3),q(x,y,1)])))
    assert len(F)==7 and all(G.has_edge(F[k-1],z) for k,z in enumerate(F))
    assert nx.check_planarity(G)[0]
    for v in G:
        d=nx.single_source_shortest_path_length(G,v,cutoff=2)
        assert not any(d.get(b)==h for a,h in d.items() for b in G[a])
    return G,F,inside,across

def seven_sets(G,F):
    idx={v:i for i,v in enumerate(G)}
    def lit(v,j): return 7*idx[v]+j+1
    with Solver(name='g4') as S:
        for v in G:
            for J in combinations(range(7),5): S.add_clause([lit(v,j) for j in J])
            for J in combinations(range(7),4): S.add_clause([-lit(v,j) for j in J])
        for a,b in G.edges:
            for j in range(7): S.add_clause([-lit(a,j),-lit(b,j)])
        for i,v in enumerate(F):
            for h in range(3): S.add_clause([lit(v,(i+2*h)%7)])
        assert S.solve()
        model=set(S.get_model())
    sets=[{v for v in G if lit(v,j) in model} for j in range(7)]
    assert all(not any(a in I and b in I for a,b in G.edges) for I in sets)
    assert all(sum(v in I for I in sets)==3 for v in G)
    return sets

# Exact separation at the proposed optimum. Zero-weight vertices may be
# omitted: every independent choice on the support extends by selecting none.
def period_matrix(G,inside,across,w):
    p=len(inside)
    states=[]
    for x in range(p):
        s=[frozenset()]
        for v in sorted(u for u in G if u[0]==x and w.get(u,0)>0):
            s+= [I|{v} for I in s if all(a not in I for a in G[v])]
        states.append(s)
    T=[]
    for x in range(p):
        T.append([[None if any(a in I and b in J for a,b in across[x])
                   else sum(w[v] for v in J)
                   for J in states[(x+1)%p]] for I in states[x]])
    M=T[0]
    for N in T[1:]: M=product(M,N)
    return M

def product(M,N):
    return [[max((a+b for a,b in zip(row,col) if a is not None and b is not None),
                 default=None) for col in zip(*N)] for row in M]

def trace_power(M,r):
    n=len(M)
    R=[[0 if i==j else None for j in range(n)] for i in range(n)]
    while r:
        if r&1: R=product(R,M)
        r//=2
        if r: M=product(M,M)
    return max(R[i][i] for i in range(n) if R[i][i] is not None)

def full(p,m):
    @lru_cache(None)
    def rec(left):
        if not left: return [()]
        i=(left&-left).bit_length()-1
        x,y=i%p,i//p
        out=[]
        for j in (p*y+(x+1)%p,p*y+(x-1)%p,i+p):
            if (left>>j)&1:
                out.extend(((i,j),)+s for s in rec(left^(1<<i)^(1<<j)))
        return out
    return rec((1<<(p*m))-1)

def canon(p,m,t):
    def key(s,d,e):
        def f(i): return (s*(i%p)+d)%p+p*(m-1-i//p if e else i//p)
        return tuple(sorted(tuple(sorted((f(i),f(j)))) for i,j in t))
    return min(key(s,d,e) for s in (-1,1) for d in range(p) for e in (0,1))

R=(1,3,5,11,101)
def run(p,m,ts,label):
    hist=Counter()
    for t in sorted({canon(p,m,t) for t in ts}):
        G,F,inside,across=cylinder(p,m,t)
        cols=seven_sets(G,F)
        # Restricted orbit LP: the seven lifted independent sets cover
        # each orbit three times. Summing their constraints gives 3W<=7A.
        # F-weights attain that restricted optimum; separate against ALL
        # independent sets by the max-plus trace, not just the seven columns.
        w={v:1 for v in F}
        assert all(len(I.intersection(w))==3 for I in cols)
        M=period_matrix(G,inside,across,w)
        vals=tuple((r*sum(w.values()),trace_power(M,r)) for r in R)
        assert all(3*W==7*A for W,A in vals)
        hist[vals]+=1
    print(label,"p,m",p,m,"multiplicities of exact (W,A) sequences:",dict(hist),flush=True)

run(3,4,full(3,4),"five-ring")
for m in range(1,6): run(4,m,full(4,m),"fully paired")
for m in (2,3,4,5,6,8,11):
    ts=[]
    for f in (lambda y:1,lambda y:1+y%2,lambda y:1+2*(y%2),
              lambda y:1+y,lambda y:1+y//2,lambda y:1+abs(m//2-y)):
        ts.append(tuple((4*y+f(y)%4,4*y+(f(y)+1)%4) for y in range(m)))
    run(4,m,ts,"central pair")

# A height-independent (5:2) certificate might rule out even the untested
# patterns. Fold N and S of each port square to the same pair. In each
# column use one matching of K4; keep the pair across a contracted vertical
# bridge and switch to its mate across an uncontracted one. Across columns
# the required path between the folded ports has length 2 or 3.
D=[frozenset(z) for z in combinations(range(1,6),2)]
P=[[(1,2),(3,4)],[(1,3),(2,4)],[(1,4),(2,3)]]
P=[[frozenset(z) for z in pal] for pal in P]
def paths(a,b):
    short=next((x for x in D if not x&a and not x&b),None)
    long=next(((x,y) for x in D for y in D if not x&a and not x&y and not y&b),None)
    assert short is not None and long is not None
    return short,long
checked=0
for i in range(3):
    assert not P[i][0]&P[i][1]
    for j in range(3):
        if i!=j:
            for a in P[i]:
                for b in P[j]:
                    paths(a,b)
                    checked+=1
a,b=P[0][0],P[1][0]
s,(x,y)=paths(a,b)
print("universal 5:2 square-port extension:",checked,"ordered cross-palette endpoints;",
      "example contracted/uncontracted paths",
      [sorted(z) for z in (a,s,b)],[sorted(z) for z in (a,x,y,b)])
```
