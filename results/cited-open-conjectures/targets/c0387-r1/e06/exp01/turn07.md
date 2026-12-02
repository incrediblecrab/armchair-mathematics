```python
from itertools import permutations, product, combinations
from functools import lru_cache
from collections import Counter, deque
from math import comb, prod
import random
import networkx as nx

# Try to eliminate the two-step-completeness assumption. Each interface has
# a private outgoing and incoming copy of its adjacent braid-gap capacities.
# A missing low-prefix x high-prefix rectangle makes those two gaps eligible
# to be matched. Greedily exhaust the most restrictive low prefixes first.
# Linearize EACH min of residual capacities by stellar edge subdivisions,
# including edges involving rays inserted at earlier interfaces.
rng = random.Random(261006422)

def bits(m):
    return [i for i in range(m.bit_length()) if m >> i & 1]

def union(ms):
    z = 0
    for m in ms:
        z |= m
    return z

def graph(shape,E):
    off = [sum(shape[:i]) for i in range(len(shape))]
    G = nx.DiGraph()
    G.add_nodes_from(range(sum(shape)))
    for i,rows in enumerate(E):
        j = (i+1)%len(shape)
        for u,row in enumerate(rows):
            for v in bits(row):
                G.add_edge(off[i]+u,off[j]+v,w=int(j==0))
    return G

def twofull(shape,E):
    return all(union(E[(i+1)%len(E)][v] for v in bits(m))
               == (1<<shape[(i+2)%len(E)])-1
               for i,rows in enumerate(E) for m in rows)

def random_sparse(shape):
    while True:
        E = []
        for i,a in enumerate(shape):
            b = shape[(i+1)%len(shape)]
            p = rng.choice((.28,.40,.55,.68))
            while True:
                rows = tuple(sum((rng.random()<p)<<v for v in range(b)) for _ in range(a))
                if all(rows) and union(rows)==(1<<b)-1:
                    break
            E.append(rows)
        if not twofull(shape,E) and nx.is_strongly_connected(graph(shape,E)):
            return E

@lru_cache(None)
def chains(a):
    out = []
    for p in permutations(range(a)):
        z = 0
        hs = []
        for i in p[:-1]:
            z |= 1<<i
            hs.append(z)
        out.append(hs)
    return out

def gamma(h,s):
    g = []
    for i in range(s//2+1):
        g.append(h[i]-sum(comb(s-2*j,i-j)*z for j,z in enumerate(g)))
    return tuple(g)

def direct(G,k):
    # Independent bounded integer variable elimination; cache results on each
    # already-assigned separator, with original arc tests, not the savings model.
    n = len(G)
    up = nx.single_source_dijkstra_path_length(G,0,weight="w")
    dn = nx.single_source_dijkstra_path_length(G.reverse(copy=False),0,weight="w")
    D = [range(-k*dn[i],1+k*up[i]) for i in range(n)]
    U = G.to_undirected()
    order = [0]
    while len(order)<n:
        v = min(set(G)-set(order),key=lambda v:(-sum(w in order for w in U[v]),len(D[v]),v))
        order.append(v)
    seps = [tuple(v for v in order[:j] if any(w in U[v] for w in order[j:]))
            for j in range(n+1)]
    @lru_cache(None)
    def visit(j,key):
        if j==n:
            return 1
        val = dict(zip(seps[j],key))
        v = order[j]
        lo,hi = D[v].start,D[v].stop-1
        for w,z in val.items():
            if G.has_edge(w,v):
                hi = min(hi,z+k*G[w][v]['w'])
            if G.has_edge(v,w):
                lo = max(lo,z-k*G[v][w]['w'])
        total = 0
        for z in range(lo,hi+1):
            val[v] = z
            total += visit(j+1,tuple(val[w] for w in seps[j+1]))
        return total
    return visit(0,())

def refine(shape,E):
    r,s = len(shape),sum(shape)-len(shape)
    labels = [(i,H) for i,a in enumerate(shape) for H in range(1,(1<<a)-1)]
    ix = {key:j for j,key in enumerate(labels)}
    N = len(labels)
    marks = []
    for v,(i,H) in enumerate(labels):
        j = (i+1)%r
        S = ((1<<shape[i])-1)^H
        reach = union(E[i][u] for u in bits(S))
        for T in range(1,(1<<shape[j])-1):
            if not reach&T:
                marks.append((i,-S.bit_count(),-T.bit_count(),v,ix[j,T]))
    marks.sort()
    R = [[int(v==j) for j in range(N)] for v in range(N)]
    C = [row+row for row in R]  # remaining capacities, outgoing then incoming
    cost = [1]*N
    star = [set() for _ in R]
    for ch in product(*(chains(a) for a in shape)):
        f = frozenset(ix[i,H] for i,h in enumerate(ch) for H in h)
        for v in f:
            star[v].add(f)
    late = multi = biggest = 0
    for _,_,_,a,b in marks:
        b += N
        diff = [c[a]-c[b] for c in C]
        Q = deque((u,v) for u,du in enumerate(diff) if du>0
                  for v,dv in enumerate(diff) if dv<0 and not star[u].isdisjoint(star[v]))
        while Q:
            u,v = Q.popleft()
            old = star[u]&star[v]
            if not old:
                continue
            assert diff[u]*diff[v]<0
            j = len(R)
            R.append([x+y for x,y in zip(R[u],R[v])])
            C.append([x+y for x,y in zip(C[u],C[v])])
            cost.append(cost[u]+cost[v])
            diff.append(diff[u]+diff[v])
            assert cost[j]-min(C[j][a],C[j][b])==1
            late += u>=N or v>=N
            multi += max(R[-1])>1
            biggest = max(biggest,abs(diff[u]),abs(diff[v]))
            star.append(set())
            neighbors = set()
            for f in old:
                neighbors.update(f)
                fu,fv = (f-{u})|{j},(f-{v})|{j}
                for w in f:
                    star[w].remove(f)
                    if w!=u:
                        star[w].add(fu)
                    if w!=v:
                        star[w].add(fv)
                star[j].update((fu,fv))
            Q.extend((j,w) for w in sorted(neighbors) if diff[j]*diff[w]<0)
        for c,h in zip(C,cost):
            t = min(c[a],c[b])
            assert h-t==1
            c[a] -= t
            c[b] -= t
        cost = [1]*len(R)
    full = [(1<<sum(m.bit_count() for m in row))-1 for row in E]
    tight = []
    for ray in R:
        X = [[0]*a for a in shape]
        for c,(i,H) in zip(ray,labels):
            if c:
                for u in bits(H):
                    X[i][u] += c
        dmax,M = 0,[]
        for i,rows in enumerate(E):
            dif = [X[(i+1)%r][v]-X[i][u] for u,row in enumerate(rows) for v in bits(row)]
            dmax += max(dif)
            M.append(sum((d==max(dif))<<j for j,d in enumerate(dif)))
        assert dmax==1,(shape,E,X,dmax)
        tight.append(M)
    faces = set().union(*star)
    facets = len(faces)
    for f in faces:
        M = full[:]
        for v in f:
            for i,z in enumerate(tight[v]):
                M[i] &= z
        assert all(M),("nonlinear",shape,E,f)
    fv = [0]*(s+1)
    for j in range(s,-1,-1):
        fv[j] = len(faces)
        if j:
            faces = {f-{v} for f in faces for v in f}
    h = tuple(sum((-1)**(j-i)*comb(s-i,j-i)*fv[i] for i in range(j+1)) for j in range(s+1))
    assert h==h[::-1]
    return (len(R)-N,late,multi,biggest,facets),h,gamma(h,s)

def check(shape,E):
    G = graph(shape,E)
    s = sum(shape)-len(shape)
    st,h,g = refine(shape,E)
    L = tuple(direct(G,k) for k in range(s//2+1))
    eh = tuple(sum((-1)**j*comb(len(G),j)*L[i-j] for j in range(i+1)) for i in range(len(L)))
    assert eh==h[:len(eh)] and min(g)>=0,(shape,E,L,h,eh,g)
    return st,L,h,g

for shape,reps in [((2,2,2),None),((2,3),32),((3,3),34),((2,2,3),30),
                   ((2,3,3),20),((2,2,2,3),16),((3,3,4),3)]:
    if reps is None:
        interfaces = [p for p in product(range(1,4),repeat=2) if union(p)==3]
        GS = (E for E in product(interfaces,repeat=3) if nx.is_strongly_connected(graph(shape,E)))
    else:
        GS = (random_sparse(shape) for _ in range(reps))
    total = Counter()
    best = None
    profiles = set()
    for E in GS:
        st,L,h,g = check(shape,E)
        m,late,multi,big,facets = st
        total.update(graphs=1,not_twofull=int(not twofull(shape,E)),subdivisions=m,
                     with_derived_endpoint=late,repeated_gap_rays=multi,certified_facets=facets)
        profiles.add(g)
        if best is None or (multi,big,late)>best[0]:
            best = ((multi,big,late),E,L,h,g)
    print(shape,dict(total),"profiles",len(profiles),"max_reuse",best[0],flush=True)
    if shape in ((2,2,2),(2,2,2,3),(3,3,4)):
        print("explicit_rows_counts_h_gamma",best,flush=True)
```
