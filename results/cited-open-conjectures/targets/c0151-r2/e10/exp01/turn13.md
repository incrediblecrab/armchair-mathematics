```python
from itertools import combinations, product
from collections import Counter
import networkx as nx
import sympy as sp

# Dense corner of the same constrained master: four fixed bags of size k,
# every outsider of size 1. If j_x counts its anchor neighbors, the
# first-order loss is k/2 times c = sum_x (9-j_x^2).
#
# For each anchor a, its neighborhood is K4-free. Consequently its
# nonneighbors cannot be independent (the 1+3 cut). All outsiders with
# exactly three anchor neighbors that miss a are independent together
# with a. Hence each anchor is missed by some outsider with j_x <= 2.
# A single such outsider must have j_x=0; two or more cost at least 10.
# Thus c>=9 and cost 9 has exactly the boundary enumerated below.
#
# Even at finite k, use simplex vectors u_i=e_i-1/4 on the anchors
# and -sum_{i adjacent to x} u_i on an outsider. The anchor/outside
# residual is j_x/4, and outsider vectors have squared norm <=1.
# This gives D >= k*c/2 - 55*q^2/16 for q outsiders, with no numerical
# calculation and no monotonicity assumption on positive energy.

def partitions(h):
    for a in range(1,h+1):
        for b in range(1,a+1):
            for c in range(1,b+1):
                d = h-a-b-c
                if 1 <= d <= c:
                    yield (a,b,c,d)

def enumerate_corner(h):
    q = h+1
    t = q+4
    stats = Counter()
    reps = {}
    seen = {}
    for sizes in partitions(h):
        labels = [i for i,z in enumerate(sizes) for _ in range(z)]
        reg = list(range(5,t))
        free = [(x,y) for x,y in combinations(reg,2) if labels[x-5]!=labels[y-5]]
        graphs = 1 << len(free)
        allg = (1 << graphs)-1
        cols = {}
        for j,p in enumerate(free):
            k = 1 << j
            cols[p] = allg//((1 << (2*k))-1)*(((1<<k)-1)<<k)
        # The deficient vertex 4 must have a neighbor in every class:
        # otherwise the corresponding anchor's nonneighbors are independent.
        for counts in product(*(range(1,z+1) for z in sizes)):
            if any(sizes[i]==sizes[i+1] and counts[i]<counts[i+1] for i in range(3)):
                continue
            stats["boundary and neighborhood orbits"] += 1
            base = set(combinations(range(4),2))
            base.update((a,x) for x in reg for a in range(4) if a!=labels[x-5])
            i = 5
            for z,s in zip(sizes,counts):
                base.update((4,x) for x in range(i,i+s))
                i += z
            def clique(vertices):
                u = allg
                for a,b in combinations(sorted(vertices),2):
                    if (a,b) not in base:
                        u &= cols.get((a,b),0)
                        if not u:
                            break
                return u
            # Without 4 the graph is 4-partite; 4 sees no anchor.
            live = allg
            for K in combinations(reg,4):
                live &= ~clique((4,)+K)
            if not live:
                continue
            def ob(r):
                k = r.bit_count()
                redroots = [i for i in range(4) if r>>i&1]
                z = [0]*(1<<q)
                for K in combinations(redroots+list(range(4,t)),k+1):
                    S = sum(1<<(x-4) for x in K if x>=4)
                    z[S] |= clique(K)
                for i in range(q):
                    bit = 1<<i
                    for a in range(0,1<<q,2*bit):
                        for b in range(a,a+bit):
                            z[b+bit] |= z[b]
                return z
            for r in (1,2,4,8,3,5,9):
                red,blue = ob(r),ob(15^r)
                for a in range(1<<q):
                    new = live & (red[a] | blue[(1<<q)-1-a])
                    if new!=live:
                        stats["effective coloring cuts"] += 1
                        live = new
                    if not live:
                        break
                if not live:
                    break
            while live:
                b = live&-live
                live ^= b
                m = b.bit_length()-1
                stats["surviving free masks"] += 1
                edges = base | {p for j,p in enumerate(free) if m>>j&1}
                g = nx.Graph()
                g.add_nodes_from((i,{"anchor":i<4}) for i in range(t))
                g.add_edges_from(edges)
                key = tuple(sorted((i<4,g.degree[i],tuple(sorted((j<4,g.degree[j])
                                                       for j in g[i]))) for i in g))
                bucket = seen.setdefault(key,[])
                if any(nx.is_isomorphic(g,g0,node_match=lambda a,b:a==b) for g0 in bucket):
                    continue
                bucket.append(g)
                mask = sum(1<<j for j,p in enumerate(combinations(range(t),2)) if p in edges)
                reps[mask] = sp.Matrix(t,t,lambda i,j:int(g.has_edge(i,j)))
                # Audit accepted masks directly from the definitions.
                adj = [sum(1<<j for j in g[i]) for i in range(t)]
                d = [0]*(1<<t)
                for s in range(1,1<<t):
                    b = s&-s
                    d[s] = max(d[s^b],1+d[(s^b)&adj[b.bit_length()-1]])
                assert d[-1]==4 and not any(
                    d[s]<=k and d[-1-s]<=4-k for s in range(1<<t) for k in (1,2))
    print("order",t,"cost-9 census",dict(stats),"rooted isomorphism classes",len(reps),
          flush=True)
    return reps

def spectrum(A,k):
    t = A.rows
    n = 4*k+t-4
    P = (A*sp.diag(*([k]*4+[1]*(t-4)))).charpoly().as_poly()
    roots = P.intervals(eps=sp.Rational(1,10**13))
    assert sum(m for _,m in roots)==t
    pos = []
    for (a,b),m in roots:
        if b>0:
            assert a>=0
            pos.append((int(sp.floor(a*10**10)),int(sp.ceiling(b*10**10)),m))
    target = sp.Rational(9,16)*n*n
    dl = target-sp.Rational(sum(m*b*b for a,b,m in pos),10**20)
    du = target-sp.Rational(sum(m*a*a for a,b,m in pos),10**20)
    return dl,du,pos

for h in (4,5,6):
    reps = enumerate_corner(h)
    if not reps:
        continue
    for k in (1,10,100,10000):
        data = {m:spectrum(A,k) for m,A in reps.items()}
        best = min(data,key=lambda m:data[m][1])
        dl = min(z[0] for z in data.values())
        du = data[best][1]
        q = h+1
        floor_other = 5*k-sp.Rational(55*q*q,16)
        possible = [hex(m) for m,z in data.items() if z[0]<=du]
        print("k",k,"n",4*k+q,"least D at cost 9, endpoints / 1e6",
              int(sp.floor(dl*10**6)),int(sp.ceiling(du*10**6)),
              "possible attaining masks",possible,"D lower bound at larger cost",floor_other,
              "global minimum isolated",floor_other>du,
              "best positive root intervals (endpoints / 1e10, multiplicity)",data[best][2],
              flush=True)
        if k==10000:
            A = reps[best]
            z,x = sp.symbols("z x")
            P = (A*sp.diag(*([z]*4+[1]*q))).charpoly(x).as_expr()
            print("best quotient characteristic polynomial, bag parameter z:",
                  sp.factor(P),flush=True)
```
