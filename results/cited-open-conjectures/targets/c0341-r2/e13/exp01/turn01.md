```python
from itertools import combinations
from collections import Counter
from fractions import Fraction as Q
import networkx as nx
import numpy as np
from scipy.optimize import milp, Bounds, LinearConstraint
from scipy.sparse import coo_matrix

# Rim 0..5, poles 6 and 7. A zero label is allowed throughout.
E = [(p,i) for p in (6,7) for i in range(6)] + [(i,(i+1)%6) for i in range(6)]
G = nx.Graph(E)
cycles = []
for r in range(3,9):
    for V in combinations(range(8),r):
        H = G.subgraph(V)
        if all(deg == 2 for _,deg in H.degree()) and nx.is_connected(H):
            cycles.append([i for i,(u,v) in enumerate(E) if u in V and v in V])
print("chordless cycle lengths:", sorted(Counter(map(len,cycles)).items()), flush=True)

def search(klo, khi, seconds):
    lo, hi, integ, obj = [], [], [], []
    ri, ci, val, lb, ub = [], [], [], [], []
    def var(a,b,integer=False,cost=0):
        i = len(lo)
        lo.append(a); hi.append(b); integ.append(int(integer)); obj.append(cost)
        return i
    def row(terms, a=-np.inf, b=np.inf):
        r = len(lb); lb.append(a); ub.append(b)
        for i,c in terms:
            ri.append(r); ci.append(i); val.append(c)
    def bits(top):
        return [(var(0,1,True),1<<j) for j in range(top.bit_length())]
    def mult(bit,x,B,cost):
        z = var(-B,B,cost=cost)
        row([(z,1),(bit,-B)], b=0)
        row([(z,-1),(bit,-B)], b=0)
        row([(z,1),(x,-1),(bit,B)], b=B)
        row([(z,-1),(x,1),(bit,B)], b=B)
    K = bits(khi)
    row(K,klo,khi)
    D = [bits(khi+1) for _ in E]
    for ds in D:
        row(ds+[(i,-v) for i,v in K], b=1)
    for C in cycles:
        for f in range(1,len(C)+1,2):
            for F in combinations(C,f):
                # sum of chosen path lengths >= 2k+3.
                terms = [(i,(2 if e not in F else -2)*v) for e in C for i,v in D[e]]
                row(terms+[(i,2*(f-1)*v) for i,v in K], a=-3*(f-1))
    # A largest spoke can always be moved to edge (6,0).
    for e in range(1,12):
        row(D[0]+[(i,-v) for i,v in D[e]], a=0)

    ap, am = var(0,1,cost=1), var(0,1,cost=-1)
    bp = [var(0,1) for _ in range(8)]
    bm = [var(0,1) for _ in range(8)]
    U = [var(0,1) for _ in E]
    L = [var(0,1,cost=1) for _ in E]
    row([(i,1) for i in [ap,am]+bp+bm+U+L],1,1)
    h = var(-2,2)
    row([(h,1),(ap,-2),(am,2)]+[(i,-1) for i in bp]+[(i,1) for i in bm],0,0)
    for bit,power in K:
        mult(bit,h,2,power)
    Cdual = []
    for e in range(len(E)):
        c = var(-1,1); Cdual.append(c)
        row([(c,1),(U[e],-1),(L[e],1)],0,0)
        for bit,power in D[e]:
            mult(bit,c,1,power)
    for s in range(256):
        terms = [(ap,1),(am,-1)]
        for v in range(8):
            if s>>v&1:
                terms += [(bp[v],1),(bm[v],-1)]
        terms += [(Cdual[e],1) for e,(u,v) in enumerate(E) if s>>u&1 and not s>>v&1]
        row(terms,a=0)
    A = coo_matrix((val,(ri,ci)),shape=(len(lb),len(lo))).tocsc()
    res = milp(obj, integrality=integ, bounds=Bounds(lo,hi),
               constraints=LinearConstraint(A,lb,ub),
               options={"time_limit":seconds,"mip_rel_gap":0})
    print("joint search", (klo,khi), "status", res.status, "incumbent", res.fun,
          "dual bound", getattr(res,"mip_dual_bound",None), flush=True)
    if res.x is None or res.fun >= -1e-8:
        return
    x = res.x
    dec = lambda bs: sum(round(x[i])*p for i,p in bs)
    k,d = dec(K),list(map(dec,D))
    assert klo <= k <= khi and all(0 <= z <= k+1 for z in d)
    for C in cycles:
        for f in range(1,len(C)+1,2):
            for F in combinations(C,f):
                assert sum(2*k+3-2*d[e] if e in F else 2*d[e] for e in C)>=2*k+3
    rat = lambda i: max(Q(0),Q(float(x[i])).limit_denominator(10**6))
    a = rat(ap)-rat(am)
    b = [rat(i)-rat(j) for i,j in zip(bp,bm)]
    u,l = list(map(rat,U)),list(map(rat,L))
    def lhs(s):
        return (a+sum(b[i] for i in range(8) if s>>i&1)
                +sum(u[e]-l[e] for e,(i,j) in enumerate(E) if s>>i&1 and not s>>j&1))
    a += max(Q(0),-min(map(lhs,range(256))))
    rhs = a*(2*k+1)+sum(b)*k+sum(u[e]*d[e]-l[e]*(d[e]-1) for e in range(18))
    assert min(map(lhs,range(256))) >= 0
    print("rational witness RHS:",rhs,flush=True)
    if rhs < 0:
        print("EXACT HIT",k,d,"a,b,u,l =",str(a),*[[str(t) for t in z] for z in (b,u,l)],flush=True)

search(3,3,20)
search(2,17,25)

# Exact structural test for reducing the search without relying on MILP bounds.
# Write y=2d, N=2k+3. Try extracting ONE cut from y at a time (N -> N-1).
# The residual has integral labels and even unsigned sum on every cycle.
# On a cycle and odd pattern F, half-slack is (dist(y,F)-N)/2 in integer units.
# A supported cut at Hamming distance h from F consumes (h-1)/2 such units.
for r in sorted(set(map(len,cycles))):
    odd = [z for z in range(1<<r) if z.bit_count()%2]
    even = [z for z in range(1<<r) if not z.bit_count()%2]
    maxcost = max(((f^c).bit_count()-1)//2 for f in odd for c in even)
    print("cycle length",r,"max extraction cost",maxcost)
    if maxcost > 1:
        # Only positive slack 1 can block, and only on the unique hexagon.
        # Its bad cuts each consume 2, hence have total mass <= 1/2 per F.
        # Two slack-1 patterns have Hamming distance <= 2+4/N < 4 (N>=4).
        H = nx.Graph()
        H.add_nodes_from(odd)
        H.add_edges_from((a,b) for a,b in combinations(odd,2) if (a^b).bit_count()<=2)
        omega = max(map(len,nx.find_cliques(H)))
        print("max simultaneous slack-1 patterns",omega,
              "blocked mass upper bound",Q(omega,maxcost),flush=True)
        assert maxcost == 2 and cycles.count(next(c for c in cycles if len(c)==r)) == 1
        assert sum(len(c)==r for c in cycles)==1 and Q(omega,2)<4

# Exact N=3 stopping test. Switch the parity cut so all labels are 0 or 2.
# Contract connected zero classes. A 4-coloring of the quotient assigns
# even 3-bit words 000,011,101,110, realizing all labels as Hamming distances.
def partitions(t):
    if t==1:
        yield (0,)
    else:
        for p in partitions(t-1):
            for z in range(max(p)+2):
                yield p+(z,)
counts = Counter()
for p in partitions(8):
    n = max(p)+1
    if not all(nx.is_connected(G.subgraph([i for i in range(8) if p[i]==j])) for j in range(n)):
        continue
    adj = [set() for _ in range(n)]
    for i,j in E:
        if p[i]!=p[j]:
            adj[p[i]].add(p[j]); adj[p[j]].add(p[i])
    colors = [-1]*n
    def color(t):
        if t==n: return True
        v = max((i for i in range(n) if colors[i]<0),
                key=lambda i:(len({colors[j] for j in adj[i] if colors[j]>=0}),len(adj[i])))
        for c in range(4):
            if all(colors[j]!=c for j in adj[v]):
                colors[v]=c
                if color(t+1): return True
                colors[v]=-1
        return False
    assert color(0)
    words = [0,3,5,6]
    assert all((words[colors[p[i]]]^words[colors[p[j]]]).bit_count()==2*(p[i]!=p[j])
               for i,j in E)
    counts[n]+=1
print("N=3 connected contraction partitions exactly certified by order:",sorted(counts.items()))
```
