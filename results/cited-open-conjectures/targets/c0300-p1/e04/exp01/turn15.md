```python
from fractions import Fraction as F
from itertools import combinations, product
from collections import Counter
import networkx as nx
import numpy as np
from scipy.optimize import linprog

def dot(a,b):
    return sum(x*y for x,y in zip(a,b))

def rational(xs):
    return [F(float(x)).limit_denominator(10**7) for x in xs]

def exact_max(c,E,d,B,b):
    r=linprog([-v for v in c], A_eq=E,b_eq=d,A_ub=B,b_ub=b,method="highs-ds")
    assert r.success,r.message
    x=rational(r.x)
    y=[-q for q in rational(r.eqlin.marginals)]
    z=[-q for q in rational(r.ineqlin.marginals)]
    assert min(x)>=0 and min(z)>=0
    assert [dot(row,x) for row in E]==list(d)
    assert all(dot(row,x)<=v for row,v in zip(B,b))
    assert all(dot(y,p)+dot(z,q)>=v for p,q,v in zip(zip(*E),zip(*B),c))
    assert dot(c,x)==dot(y,d)+dot(z,b)
    return dot(c,x)

# Exterior masks on (x,y,z) and (a,b,c). The removed left vertices u,v
# are adjacent: u sees x,a, v sees y,b. There is also an edge z-c.
def indic(m):
    return tuple(int(s&m==m) for s in range(8))

one=indic(0)
zero=(0,)*8
bit=[indic(m) for m in (1,2,4)]
xy,xz,yz,tri=[indic(m) for m in (3,5,6,7)]
E=[r+zero for r in [one]+bit]+[zero+r for r in [one]+bit]
d=[8,3,3,3]*2
B=[xy+zero,zero+xy,tri+tri,xz+xz,yz+yz]
b=[2,2,2,5,5]

def aff(c=0,r=zero):
    return (c,*r)
def add(*rs):
    return tuple(map(sum,zip(*rs))) if rs else (0,)*9
def neg(r):
    return tuple(-v for v in r)

# Divide the palette into u, v, neither (capacities 3,3,2).
# The allowed z-masses in these bins have sum 3 and these box bounds.
# The same description holds for c on the other side. Their masses in
# each bin must fit disjointly. Subtract lower bounds and apply max-flow.
lo=[(aff(),add(aff(1),neg(aff(0,xz)))),
    (aff(),add(aff(1),neg(aff(0,yz)))),
    (aff(0,tri),)]
hi=[add(aff(3),neg(aff(0,xz))),add(aff(3),neg(aff(0,yz))),
    add(aff(2),neg(aff(0,xy)),aff(0,tri))]
caps=[3,3,2]
calls=0
worst=[]
for mask in range(1,7):
    J=[i for i in range(3) if mask>>i&1]
    opts={add(*rs) for rs in product(*(lo[i] for i in J))}
    opts.add(add(aff(3),*(neg(hi[i]) for i in range(3) if i not in J)))
    w=max(r[0]+s[0]+exact_max(r[1:]+s[1:],E,d,B,b) for r,s in product(opts,repeat=2))
    calls+=len(opts)**2
    assert w<=sum(caps[i] for i in J)
    worst.append(str(w))
print("Mixed fixed-law iff: 5 inequalities, certified optimizations",calls,
      "worst bin-subset loads for masks 1 through 6",worst,flush=True)
print("Overlap conditions: left xy <=2, right ab <=2, sum of triple masses <=2,"
      " left xz + right ac <=5, left yz + right bc <=5 (units of 1/8).",flush=True)

def cap(k,ports):
    edges=[(3+i,3+(i+1)%k) for i in range(k)]
    edges += [(j,3+v) for j,v in enumerate(ports)]
    cols=[I for I in range(1<<(3+k)) if all(not(I>>i&1 and I>>j&1) for i,j in edges)]
    eq=[[1]*len(cols)]+[[(I>>i)&1 for I in cols] for i in range(3)]
    ub=[[-((I>>i)&1) for I in cols] for i in range(3,3+k)]
    return [exact_max([r[I&7] for I in cols],eq,[8,3,3,3],ub,[-3]*k)
            for r in (xy,xz,yz,tri)]

L=cap(5,(1,0,2))
R=cap(5,(0,1,2))
assert max(L[0],R[0])<=2 and L[1]+R[1]<=5 and L[2]+R[2]<=5 and L[3]+R[3]<=2
print("Complementary C5 caps; exact coordinate maxima (xy,xz,yz,xyz):",
      list(map(str,L)),list(map(str,R)),flush=True)
print("Size condition: left exterior plus cap has |L|+3 vertices; right plus"
      " cap has |R|+5. Both are smaller than the join if |L|>5, |R|>3."
      " Independent degree-two right terminals imply |R|>=5. With x=z"
      " or y=z, make the two repeated attachments the ends of the cap's"
      " three consecutive ports; swap the two cap centers if necessary.",flush=True)

# Exact small-side classification using the complete graph atlas through 5
# vertices. The side is connected and has minimum degree 2 (all terminals
# have degree 2 before joining; other vertices keep their ambient degree).
small=Counter()
for G in nx.graph_atlas_g():
    if not 3<=len(G)<=5 or not nx.is_connected(G):
        continue
    deg=dict(G.degree())
    if min(deg.values())<2 or max(deg.values())>3 or any(nx.triangles(G).values()):
        continue
    for T in combinations([v for v in G if deg[v]==2],3):
        a=G.subgraph(T).number_of_edges()
        if a:
            assert G.number_of_edges()==len(G) and all(t==2 for t in deg.values())
            small[len(G),a]+=1
print("Small adjacent sides: all are cycles. Labeled terminal choices per atlas graph",
      dict(sorted(small.items())),flush=True)

# On C4, the nonterminal may copy its opposite vertex. On C5 with just
# u-v adjacent, the exterior remaining after deleting u,v is x-z-y.
# Give x,y,z the following triples; a 3-edge path a-*-*-b in a smaller
# right completion supplies the sole needed inequality h_ab<=2.
def hist(X,Y,Z):
    return tuple(sum((int(i in X)+2*int(i in Y)+4*int(i in Z))==s
                     for i in range(8)) for s in range(8))
e=hist({0,1,2},{2,3,4},{5,6,7})
assert [dot(r,e) for r in (xy,xz,yz,tri)]==[1,0,0,0]
print("C5 with exactly one terminal edge: exterior law",e,
      "only h_ab<=2 needed; path completion uses 2 new vertices.",flush=True)

# On C5 with three consecutive terminals z,u,v, x=z and the other
# remaining vertices are y,w with path y-w-z. For any coloring y,z
# overlap by >=1. They may be chosen to overlap by exactly 1, leaving
# three units for w. This gives an iff, not just a sufficient condition.
e=hist({0,1,2},{2,3,4},{0,1,2})
assert [dot(r,e) for r in (xy,xz,yz,tri)]==[1,3,1,1]
print("Last small mixed case: C5 with consecutive terminals matched in order"
      " c,a,b. Exact right-law iff: h_ab<=2, h_ac<=2, h_abc<=1."
      " Rebuildable exterior (x=z,y,z) law",e,flush=True)

# Does an arbitrary fixed exterior law actually show the distinction?
# Verify the iff independently on every discrete assignment of right
# triples up to a common relabeling of colors, by integer DP on the cycle.
triples=[s for s in range(256) if s.bit_count()==3]
A=7
disj={s:[t for t in triples if not t&s] for s in triples}
def extends(A,B,C):
    # Cycle in order z,u,v,y,w. Only u,v,z have a right neighbor.
    for U in disj[A]:
        Vs=[v for v in disj[B] if not U&v]
        Zs=[z for z in disj[C] if not U&z]
        for v,z in product(Vs,Zs):
            # The two uncolored vertices give a path of length 3 from v
            # to z. Choose disjoint triples Y outside v and W outside z.
            if (v&z).bit_count()<=2:
                return True
    return False
out=Counter()
for B0,C0 in product(triples,repeat=2):
    rule=((A&B0).bit_count()<=2 and (A&C0).bit_count()<=2 and
          (A&B0&C0).bit_count()<=1)
    actual=extends(A,B0,C0)
    assert rule==actual
    out[actual]+=1
print("Independent check with one fixed right triple:",dict(out),
      "fixed-law failures are not graph counterexamples.")
```
