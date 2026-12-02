```python
from itertools import product
from math import comb
from sympy import Matrix, eye
from sympy.matrices.normalforms import hermite_normal_form

def index(cols):
    A = Matrix(cols).T
    H = hermite_normal_form(A)
    assert H.shape == (A.rows, A.rows)
    return abs(H.det())

def sumset_counts(cols, K):
    # Offset each coordinate uniformly per summand, then pack with no carries.
    low = tuple(map(min, zip(*cols)))
    base = 1 + K*max(max(v[i]-lo for i,lo in enumerate(low)) for v in cols)
    V = {sum((z-lo)*base**i for i,(z,lo) in enumerate(zip(v,low))) for v in cols}
    assert len(V) == len(cols)
    S = {0}
    out = [1]
    for k in range(K):
        S = {a+b for a in S for b in V}
        out.append(len(S))
    return out

# Homogeneous lattice coordinates for the gate/C4 gluing:
# six source counts, six independent gate exits, two independent exits
# on each of the two remaining tripled cycle edges.
gates = ((0,1),(2,3),(4,5),(0,2),(0,1,3))
G = []
for initial in range(6):
    paths = [(initial,None,tuple(int(i==initial) for i in range(6)))]
    for h,B in enumerate(gates):
        paths = [(out,lane if h==4 else cut,v+tuple(int(lane in B and out==b) for b in B[:-1]))
                 for lane,cut,v in paths for out in (B if lane in B else (lane,))]
    for _,cut,v in paths:
        for copy in range(3):
            G.append(v+tuple(int(i==cut%2 and j==copy) for i in range(2) for j in range(2)))
assert len(G)==96 and index(G)==1
gate_L = sumset_counts(G,3)
assert gate_L == [1,96,2997,48280]
print("gate m=2: homogeneous rank/index",len(G[0]),index(G),
      "distinct sums through k=3",gate_L)

# Lattice coordinates for the masks: four independent homogeneous state
# counts, then two signed triples in bases of the even-sum lattice.
masks = (1,2,4,8,3,5,9,14,15)
E = ((0,0,0),(0,1,1),(1,0,1),(1,1,0))
def recover(v):
    a,b,c,d = v[:4]
    groups = []
    for q,lam in [(b,v[4:7]),(d,v[7:10])]:
        groups.append(tuple(q+sum(z*e[i] for z,e in zip(lam,E[1:])) for i in range(3)))
    u = [x+y for x,y in zip(*groups)]
    w = [x+c+d-y for x,y in zip(*groups)]
    return (a+b+c+d,c+d,b+d,u[0],u[1],b+c,w[0],w[1],u[2],w[2])

C = []
for word in range(16):
    x,y,z,w = [(word>>i)&1 for i in range(4)]
    state = 2*x+y
    v = (z,w,y^z^w)
    e = tuple(1-j for j in v) if y else v
    j = E.index(e)
    col = tuple(int(i==state) for i in range(4))+tuple(
        (1-2*y)*int(g==x and j==h) for g in range(2) for h in range(1,4))
    assert recover(col)==(1,)+tuple((word&m).bit_count()%2 for m in masks)
    C.append((state,col))
reduced = [col for _,col in C]
det = abs(Matrix([recover(row) for row in eye(10).tolist()]).det())
assert det == index([recover(col) for col in reduced]) == 64 and index(reduced)==1
print("code homogeneous rank 10; raw bit-coordinate index",det,"reduced index",index(reduced))

seed = ((0,1),(0,2),(1,2))
for edges,K,expected in [(seed,3,[1,56,1080,11656]),
                          (seed+((0,3),(2,4),(4,7)),2,[1,176,7968])]:
    n = 3+len(edges)
    cols = []
    for state,col in C:
        root = tuple(int(state==j) for j in (1,2,3))
        for tail in product(range(2),repeat=n-3):
            a = root+tail
            if all(a[u]+a[v]+a[z]<=1 for z,(u,v) in enumerate(edges,3)):
                cols.append(col+tail)
    I,L = index(cols),sumset_counts(cols,K)
    assert I==1 and L==expected
    print("tree n",n,"compatible-pair homogeneous rank/index",len(cols[0]),I,
          "distinct sums",L)
```
