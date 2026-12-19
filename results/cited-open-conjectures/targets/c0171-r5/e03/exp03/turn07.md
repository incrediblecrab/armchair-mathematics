```python
from math import isqrt
from collections import Counter
from functools import lru_cache
from itertools import combinations
import numpy as np

Q = 10**12
@lru_cache(None)
def inv(p):
    z = isqrt(Q*Q//p)
    return z,z+(p*z*z != Q*Q)

# A signing-independent certificate using which core edges were subdivided.
# Base order h, rank b, maximum degree d>=3, y=b-1. Suppress degree-2
# chains. Let u be the cycle rank of the graph of UNSUBDIVIDED kernel
# edges, counting its components. A spanning forest of these edges extends
# to a kernel tree, so b-u cotree edges have internal subdivision vertices.
# Cut each such chain at one end: the base spanning tree has >=b-u leaves.
# Independently extend a d-star. Two lifted tree copies join losing <=2
# leaves, giving h-r >= max(d-2,y-u-1) for any connected signing/rungs.
#
# Exactly h-R = sum_base_edges (z_Dx-z_Dy)^2, z_D=1/sqrt(2)-1/sqrt(D),
# D=base degree + rung indicator. In the expansion, a rung increases its
# diagonal term d*z_D^2 by < t/sqrt(2)-t^2 <= 1/8, t=1/sqrt(d+1).
# The subtracted cross terms can only increase; each unsubdivided edge
# subtracts at least c=2*z_3^2. The unrunged diagonal sum is at most
# (1-alpha)*y, alpha=4/(sqrt(2d)+2), by sum_v(deg(v)-2)=2y.
# Minimize over y: the two radius bounds meet at y=d+u-1.
# This gives bare gap >= alpha*(d+u-1)-u-1+c*u-j/8 for j rungs.
# A nonempty private-leaf layer costs >=lam and raises radius by <=1.
c = 5*Q//3-4*inv(6)[1]

def lower(d,u,tail=False):
    x = isqrt(2*d*Q*Q)
    alpha = 4*Q*Q//(x+(x*x != 2*d*Q*Q)+2*Q)
    lam = inv(d+2)[0]-inv(8*(d+2))[1]
    return alpha*(d+u-1)-(u+2)*Q+c*u+(0 if tail else lam)

@lru_cache(None)
def uniform(D,u):
    # For all d>=D and all direct-edge ranks <=u. Dependence on u is
    # decreasing (alpha+c<1). For d>=T>=u, the non-leaf-cost part
    # increases: alpha*(d+u-1)=2*x-4+4*(u+1)/(x+2), x=sqrt(2d).
    T = max(2*D+2,u+1)
    return min(lower(T,u,True),min(lower(d,u) for d in range(D,T)))

print("Arbitrary base ranks, signings, segment lengths and individual-sheet leaves.")
for D in (9,10,16,32,64,128,256):
    js = (0,2,8,16)
    thresholds = []
    for j in js:
        u = 0
        while uniform(D,u)>=j*(Q//8):
            u += 1
        thresholds.append(u-1)
    print("base max degree >=",D,"direct-edge rank certified through",thresholds,
          "for rung caps",js,"; forest case rung cap",uniform(D,0)//(Q//8))
print("scaled uniform margins at d>=9:",[(u,j,uniform(9,u)-j*(Q//8))
      for u,j in ((0,24),(0,25),(8,2),(9,2))])

# Independent exact metric simplification for ALL nonempty rung sets S.
# From either copy of v, follow a shortest base path via s to w, with
# or without taking the rung. Hence both copies of w are reachable
# within B[v,w]=1+min_s(dist(v,s)+dist(s,w)). The all-zero signing
# attains B[v,w] as the opposite-sheet distance: any such walk uses
# a rung, and one rung suffices. So min_v max_w B[v,w] is the EXACT
# maximum bare radius over every signing, including the balanced one.
def bfs(adj,s):
    d = [-1]*len(adj)
    d[s] = 0
    q = [s]
    for v in q:
        for w in adj[v]:
            if d[w]<0:
                d[w] = d[v]+1
                q.append(w)
    return d

def pages(L,t):
    E = []
    n = L
    for i in range(L):
        for k in range(1+8*(i==0)+5*(i==L//2)+2*(i%6==1)):
            p,n = n,n+1
            for j in range(2+(k%3==0)+(k==0 and i%4==0)):
                a = p
                for _ in range((t-1) if j==0 and i%6==3 else 0):
                    E.append((a,n))
                    a,n = n,n+1
                E.append((a,(i+j)%L))
    A = [[] for _ in range(n)]
    for v,w in E:
        A[v].append(w)
        A[w].append(v)
    d = list(map(len,A))
    D = np.array([bfs(A,v) for v in range(n)],dtype=np.int32)
    assert D.min()==0
    via = [1+D[:,v,None]+D[v,None,:] for v in range(n)]
    bare = 2*sum(inv(d[v]*d[w])[0] for v,w in E)
    inc = []
    for v in range(n):
        inc.append(Q//(d[v]+1)+2*sum(inv((d[v]+1)*d[w])[0]-inv(d[v]*d[w])[1]
                                      for w in A[v]))
    # Single-rung marginal costs are subadditive LOWER bounds on the
    # joint change: for an edge with both ends runged the omitted cross
    # term is twice the product of two negative inverse-root changes.
    anygap = bare+sum(min(0,k) for k in inc)-(int(D.max())+2)*Q
    records = []
    for j in (1,2):
        worst = None
        radii = Counter()
        for S in combinations(range(n),j):
            B = via[S[0]] if j==1 else np.minimum(via[S[0]],via[S[1]])
            r = int(B.max(axis=1).min())
            radii[r] += 1
            touched = {tuple(sorted((v,w))) for v in S for w in A[v]}
            Rlo = bare+sum(Q//(d[v]+1) for v in S)
            for v,w in touched:
                Rlo += 2*(inv((d[v]+(v in S))*(d[w]+(w in S)))[0]-inv(d[v]*d[w])[1])
            row = (Rlo-(r+1)*Q,S,r)
            if worst is None or row<worst:
                worst = row
        _,S,r = worst
        lift = [[] for _ in range(2*n)]
        for v,w in E:
            for a in range(2):
                lift[2*v+a].append(2*w+a)
                lift[2*w+a].append(2*v+a)
        for v in S:
            lift[2*v].append(2*v+1)
            lift[2*v+1].append(2*v)
        assert min(max(bfs(lift,v)) for v in range(2*n))==r
        records.append((j,sorted(radii.items()),worst))
    print("pages",L,t,"base (order,rank,maxdegree)",(n,len(E)-n+1,max(d)),
          "all nonempty rung sets lower gap",anygap,"; 1,2 rung results",records)

for L,t in ((13,1),(13,7),(27,1),(27,7)):
    pages(L,t)
```
