```python
from collections import Counter

# Independent compact certificate. Drop every logged numerical screen,
# including t^2 < 4*Delta. Truncate t to u=min(t,3), NOT the graph:
# 2r <= N-Delta+2+s+u, and the index lower bound increases with t.
# Here s=1 denotes the two-edge arm. No packing near a special hub.
def pack(N,D,L,r):
    B=3*L+5*(N-L)
    a=N-L
    e=8*r*D*B-a*a*B-D*L**3
    return e>0 and e*e>4*a*a*B*D*L**3

def edge(N,D,u,s,r):
    a=2*(D*N-u)
    b=2*u*(D+3)
    c=(2*r-s)*(D+3)
    e=D*c*c-3*a*a-b*b
    return c>0 and e>0 and e*e>12*a*a*b*b

counts=Counter()
last={}
for L in range(2,45):
    for N in range(max(3,L),8*L):
        for D in range(3,min(N,N-L+3)+1):
            if not pack(N,D,L,L): continue
            for u in (1,2,3):
                for s in (0,1):
                    r=min(L,(N-D+2+s+u)//2)
                    if not pack(N,D,L,r): continue
                    counts["packed"]+=1
                    if edge(N,D,u,s,r):
                        counts["surviving"]+=1
                        last["surviving"]=(N,D,L,u,s,r)
                    # Audit whether the parity gain in the radius is needed.
                    r2=min(2*L,N-D+2+s+u)
                    a=2*(D*N-u)
                    b=2*u*(D+3)
                    c=(r2-s)*(D+3)
                    e=D*c*c-3*a*a-b*b
                    if c>0 and e>0 and e*e>12*a*a*b*b:
                        counts["edge with unrounded radius"]+=1
                        last["unrounded"]=(N,D,L,u,s,r,r2)
print("compressed certificate counts:",dict(counts), "last:",last)

# Audit the only obstruction to strict index increase on deletion:
# a deleted edge leaving an even path. After pendant reduction, restoring
# that edge creates a cycle and <=2 arms on ADJACENT cycle vertices.
# For cycle order >=4 the longer arm's root has eccentricity <= floor(N/2);
# triangle cases are checked directly from edge products.
from math import isqrt
from fractions import Fraction as Q
import networkx as nx
for x,y in ((0,0),(1,0),(1,1),(2,0),(2,1)):
    g=nx.cycle_graph(3)
    for v,length in enumerate((x,y)):
        nx.add_path(g,[v]+[(v,i) for i in range(length)])
    prod=Counter(g.degree(a)*g.degree(b) for a,b in g.edges())
    r=nx.radius(g)
    lower=sum(Q(k*10**6,isqrt(j*10**12)+1) for j,k in prod.items())
    assert lower>=r
    print("triangle arms",x,y,"edge products",dict(sorted(prod.items())),"radius",r)
```
