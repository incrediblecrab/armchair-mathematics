```python
from collections import Counter, defaultdict
from functools import cache
from itertools import product
import networkx as nx

# Audit the cut classification without assuming any particular terminal
# adjacency. A[M] is the largest independent set when only terminals in
# mask M are allowed. A two-edge join has alpha=max_M A[M]+B[3^M].
def ht(n):
    return (3*n+7)//8

def profiles(n, other):
    top = 12-ht(other-2)
    if top < ht(n):
        return []
    out = []
    for z in range(ht(n-2), top+1):
        for du,dv in product(range(2),repeat=2):
            u,v = z+du,z+dv
            for both in range(max(u,v), min(top,u+1,v+1)+1):
                p = (z,u,v,both)
                if any(p[m] < ht(n-2+m.bit_count()) for m in range(4)):
                    continue
                # Put a length-three path between the distinct, cofacial
                # terminals, whose degrees inside the side are at most two.
                path_alpha = max(both,1+u,1+v)
                if path_alpha >= ht(n+2):
                    out.append(p)
    return out

cut_types = defaultdict(set)
for n in range(2,17):
    m = 32-n
    for A,B in product(profiles(n,m),profiles(m,n)):
        if max(A[i]+B[3^i] for i in range(4)) != 12:
            continue
        if n%8 == 0:
            assert A[3]==3*n//8 and B[3]==3*m//8
            cut_types[n,m].add("both sides tight")
        else:
            assert {n%8,m%8} == {2,6}
            a,b,P,Q = (n,m,A,B) if n%8==2 else (m,n,B,A)
            assert P[0] == 3*(a-2)//8 and P[3] == P[0]+1
            assert Q[0]==Q[1]==Q[2]==Q[3]-1
            assert max(Q[3],1+Q[1],1+Q[2]) == 3*(b+2)//8
            cut_types[n,m].add("tight after deleting two / adding path")
print("2-edge cut orders allowed by exact terminal profiles:",
      [(p,sorted(c)) for p,c in sorted(cut_types.items())])
# In the (2,30) case neither vertex on the order-two side is cubic:
# two internal degree contributions and two cut edges give degree sum 4.
# Thus this exception cannot represent a nontrivial cut of a cubic kernel.

# Seek a certificate requiring no graph6 decoding or solver: recognize
# the unique cubic host, compute its entire maximum-set histogram, then
# test whether one independent set and cyclic shifts give exact balance.
g = nx.Graph()
g.add_nodes_from(range(32))
for i in range(16):
    g.add_edges_from([(i,(i+1)%16),(i,16+i),(16+i,16+(i+2)%16)])
reference = nx.from_graph6_bytes(
    b"_hCGKE?O?@_AG@C???W?G??K?GO??O?AC??C???_???_??DA??O?G?G???AOG??@?_??????GWA??A????GS")
print("GP(16,2) is the census cubic host:", nx.is_isomorphic(g,reference))
assert nx.check_planarity(g)[0] and nx.is_connected(g)
assert all(d==3 for _,d in g.degree()) and not any(nx.triangles(g).values())

adj = [sum(1<<j for j in g[i]) for i in g]
@cache
def alpha(s):
    if not s:
        return 0
    b=s&-s;t=s^b
    return max(alpha(t),1+alpha(t&~adj[b.bit_length()-1]))

def maxima(s,m=0):
    if not s:
        yield m
        return
    b=s&-s;t=s^b;u=t&~adj[b.bit_length()-1]
    if alpha(s)==alpha(t):
        yield from maxima(t,m)
    if alpha(s)==1+alpha(u):
        yield from maxima(u,m|b)

V=(1<<32)-1
ms=set(maxima(V))
def shift(m,k):
    return sum(1<<(16*(i//16)+(i+k)%16) for i in range(32) if m>>i&1)

print("alpha",alpha(V),"maximum sets",len(ms),"by number of outer vertices",
      dict(sorted(Counter((s&65535).bit_count() for s in ms).items())))
assert alpha(V)==12
for step in (2,1):
    seeds=[]
    for s in sorted(ms):
        cols=[shift(s,k) for k in range(0,16,step)]
        if all(8*sum(c>>i&1 for c in cols)==3*len(cols) for i in range(32)):
            seeds.append(s)
    if seeds:
        s=seeds[0]
        cols=[shift(s,k) for k in range(0,16,step)]
        assert set(cols)<=ms
        print("cyclic exact certificate: eligible seeds",len(seeds),
              "outer indices",[i for i in range(16) if s>>i&1],
              "inner indices",[i for i in range(16) if s>>(16+i)&1],
              "shift step",step,"columns",[f"{c:08x}" for c in cols],
              "common marginal numerator/denominator",3*len(cols)//8,len(cols))
        break
else:
    print("No single-orbit certificate; the previously verified eight masks still apply.")
```
