```python
from collections import deque
from itertools import combinations, product
from fractions import Fraction as F
import networkx as nx
import sympy as sp

# Test a parameter-independent obstruction on explicit quotient graphs.
# In an antipodal cover of diameter d every quotient closed walk of length
# < d lifts closed. If a sequence of edge-preserving maps contracts all
# walks to a point, moving each vertex at most h per step, the boundaries
# of the intervening strips have length <= 2+2h. This tests that obstruction
# without iterating over possibly enormous odd-fold t intervals.

def subspaces(n, h, singular=None):
    levels = [{frozenset({0})}]
    allowed = [x for x in range(1,1<<n) if singular is None or singular(x)]
    for _ in range(h):
        nxt = set()
        for U in levels[-1]:
            for v in allowed:
                if v in U: continue
                W = frozenset(x^v for x in U)
                if singular is None or all(singular(x) for x in W):
                    nxt.add(U|W)
        levels.append(nxt)
    return levels

def grass_edges(spaces):
    G = nx.Graph()
    G.add_nodes_from(spaces)
    for U,V in combinations(spaces,2):
        if 2*len(U&V)==len(U): G.add_edge(U,V)
    return G

def addline(U,e):
    return U|frozenset(x^e for x in U)

def contraction(G, maps, expected):
    cur = {u:u for u in G}
    peak = 0
    for move in maps:
        images = set(cur.values())
        f = {u:move(u) for u in images}
        for u,v in f.items():
            assert v in G
            if u==v: continue
            if G.has_edge(u,v): peak=max(peak,1)
            else:
                assert not G[u].keys().isdisjoint(G[v].keys())
                peak=max(peak,2)
        nxt = {u:f[v] for u,v in cur.items()}
        assert all(nxt[u]==nxt[v] or G.has_edge(nxt[u],nxt[v]) for u,v in G.edges)
        cur = nxt
    assert len(set(cur.values()))==1 and peak==expected
    return len(G),G.number_of_edges(),peak,2+2*peak

def grass_maps(n):
    def split(U,e):
        H=frozenset(v for v in U if not v&e)
        return U if H==U else addline(H,e)
    def shift(U,i,j):
        if (1<<j) not in U or (1<<i) in U: return U
        return frozenset(v^(1<<j)^(1<<i) if v&(1<<j) else v for v in U)
    return ([lambda U,e=1<<i:split(U,e) for i in range(n)] +
            [lambda U,i=i,j=j:shift(U,i,j)
             for i in range(n) for j in range(i+1,n)])

lev=subspaces(5,3)
G=grass_edges(lev[2])
print("Explicit contractions: (vertices, edges, max step, max strip-boundary length)")
print("Grassmann J_2(5,2)",contraction(G,grass_maps(5),1))
D=nx.Graph()
D.add_nodes_from(lev[2]|lev[3])
D.add_edges_from((U,V) for U in lev[2] for V in lev[3] if U<V)
target=frozenset(range(4))
print("doubled Grassmann, middle levels 2 and 3",
      contraction(D,grass_maps(5)+[lambda U:target],2))

for typ,h in (("symplectic",3),("hyperbolic D",4)):
    mask=(1<<h)-1
    def polar(x,y):
        return ((((x&mask)&(y>>h))^((y&mask)&(x>>h))).bit_count())%2
    if typ=="symplectic":
        us={U for U in subspaces(2*h,h)[-1]
            if all(not polar(x,y) for x,y in combinations(U,2))}
    else:
        us=subspaces(2*h,h,lambda x:((x&mask)&(x>>h)).bit_count()%2==0)[-1]
    G=grass_edges(us)
    def onto(U,e):
        return U if e in U else addline(frozenset(x for x in U if not polar(x,e)),e)
    print(typ,contraction(G,[lambda U,e=1<<i:onto(U,e) for i in range(h)],1))
    if typ=="hyperbolic D":
        # Replacing each halved edge u-v by a length-two path u-w-v
        # and retracting w to any one of its neighbors changes u-v by
        # at most a triangle. Full-graph strip boundaries project to
        # halved closed walks of no greater length.
        colors=nx.bipartite.color(G)
        half={U for U in G if not colors[U]}
        rho={U:U if U in half else next(iter(G[U])) for U in G}
        H=nx.Graph()
        H.add_nodes_from(half)
        for W in set(G)-half: H.add_edges_from(combinations(G[W],2))
        assert all(rho[u]==rho[v] or H.has_edge(rho[u],rho[v]) for u,v in G.edges)
        assert all(any(w in G[v] and
                       (u==rho[w] or H.has_edge(u,rho[w])) and
                       (v==rho[w] or H.has_edge(v,rho[w])) for w in G[u])
                   for u,v in H.edges)
        print("halved hyperbolic D: vertices, edges, inherited loop bound",
              len(H),H.number_of_edges(),4)

def cayley_test(label,N,steps,masks,expected):
    steps=set(steps)-{0}
    dist={0:0}
    Q=deque([0])
    while Q:
        u=Q.popleft()
        for s in steps:
            v=u^s
            if v not in dist: dist[v]=dist[u]+1; Q.append(v)
    assert len(dist)==1<<N
    old=(1<<N)-1
    peak=0
    for drop in masks:
        new=old&~drop
        assert all((s&new)==0 or (s&new) in steps for s in steps)
        peak=max(peak,max(dist[u&(old^new)] for u in dist))
        old=new
    assert old==0 and peak==expected
    print(label,(len(dist),len(dist)*len(steps)//2,peak,2+2*peak))

n=3
S=[sum((((u>>i)&(v>>j)&1)<<(i*n+j)) for i in range(n) for j in range(n))
   for u,v in product(range(1,1<<n),repeat=2)]
cayley_test("bilinear 3x3 over F2",9,S,[7<<(3*i) for i in range(3)],1)

n=5
ij=list(combinations(range(n),2))
S=[sum(((((u>>i)&(v>>j))^((v>>i)&(u>>j)))&1)<<l
       for l,(i,j) in enumerate(ij)) for u,v in product(range(1,1<<n),repeat=2)]
masks=[sum(1<<l for l,pair in enumerate(ij) if i in pair) for i in range(n)]
cayley_test("alternating 5x5 over F2",len(ij),S,masks,1)

def mul4(a,b):
    v=(a if b&1 else 0)^((a<<1) if b&2 else 0)
    return v^7 if v&4 else v
n=3
ij=list(combinations(range(n),2))
def herm(v):
    return (sum(int(bool(x))<<i for i,x in enumerate(v))+
            sum(mul4(v[i],mul4(v[j],v[j]))<<(n+2*l) for l,(i,j) in enumerate(ij)))
S=[herm(v) for v in product(range(4),repeat=n)]
masks=[(1<<i)+sum(3<<(n+2*l) for l,pair in enumerate(ij) if i in pair) for i in range(n)]
cayley_test("Hermitian 3x3 over F4",9,S,masks,2)

# Complete the unbounded-valency even incidence-hexagon test.
# d=12 requires r=3,j=2. With x=theta_1/k and
# u2=(k*x^2-1)/(k-1), beating d-1 requires g(x)<0.
k,x,z,w=sp.symbols("k x z w")
g=121*k*x*x-100*(k-1)*x+42*(k-1)-121
discr=sp.discriminant(g,x)
print("hexagon incidence: discriminant at k=6+w:",sp.expand(discr.subs(k,6+w)))
assert all(a<0 for a in sp.Poly(discr.subs(k,6+w),w).all_coeffs())
# Since 3 divides k and k>=3, only k=3 is left. At k=3 the degree-six
# nonfiber polynomial is negative at 5/2, so its largest root exceeds 5/2.
p0,p1=1,z
for i in range(1,6): p0,p1=p1,sp.expand(z*p1-(3 if i==1 else 2)*p0)
print("k=3: P6, P6(5/2), g(5/6+w):",p1,p1.subs(z,sp.Rational(5,2)),
      sp.expand(g.subs({k:3,x:sp.Rational(5,6)+w})))
assert p1.subs(z,sp.Rational(5,2))<0
assert all(a>0 for a in sp.Poly(g.subs({k:3,x:sp.Rational(5,6)+w}),w).all_coeffs())
```
