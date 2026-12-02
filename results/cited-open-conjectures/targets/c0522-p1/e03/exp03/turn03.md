```python
from collections import Counter, defaultdict
from itertools import combinations, combinations_with_replacement, product
import networkx as nx

n, p = 20, 5
FULL = (1 << n) - 1
ij = list(combinations(range(4), 2))

def bits(x):
    while x:
        b = x & -x
        yield b.bit_length() - 1
        x ^= b

def rot(x, j, m):
    return ((x << j) | (x >> (m-j))) & ((1 << m)-1)

def sym(m, ds):
    return sum(1 << i for i in {z % m for d in ds for z in (d, -d)})

def graph(A):
    h = nx.Graph()
    h.add_nodes_from(range(n))
    h.add_edges_from((i,j) for i,a in enumerate(A) for j in bits(a) if i < j)
    return h

def signature(A, reps):
    # Constant positive mu on complement-nonedges, and constant local
    # profile at vertices. A disconnected coedge-transitive regular H
    # must be a disjoint union of equal cliques, and is circulant.
    mu = None
    for i in reps:
        for j in bits(FULL ^ (A[i] | (1 << i))):
            c = (A[i] & A[j]).bit_count()
            if not c or (mu is not None and c != mu):
                return None
            mu = c
    prof = {tuple(sorted((A[i] & A[j]).bit_count() for j in bits(A[i])))
            for i in reps}
    if len(prof) == 1:
        return (A[0].bit_count(), mu, next(iter(prof)))
    return None

circs = defaultdict(list)
for z in range(1 << 10):
    a = sym(n, [i+1 for i in bits(z)])
    if a.bit_count() > 7:
        continue
    A = [rot(a,i,n) for i in range(n)]
    sig = signature(A, (0,))
    if sig is not None:
        h = graph(A)
        if not any(nx.is_isomorphic(h,g) for g in circs[sig]):
            circs[sig].append(h)

neg = [sum(1 << (-j % p) for j in bits(x)) for x in range(32)]
masks = [[x for x in range(32) if x.bit_count() == w] for w in range(6)]
neck = [[x for x in ms if x == min(rot(x,j,p) for j in range(p))]
        for ms in masks]
parts = [[[rot(x,j,p) << (p*i) for j in range(p)] for x in range(32)]
         for i in range(4)]
diag = (0, sym(p,[1]), sym(p,[2]), sym(p,[1,2]))
reps = (0,5,10,15)

def adjacency(D, cross):
    a,b,c,d,e,f = cross
    rows = ((D[0],a,b,c), (neg[a],D[1],d,e),
            (neg[b],neg[d],D[2],f), (neg[c],neg[e],neg[f],D[3]))
    return [v|w|x|y for row in rows
            for v,w,x,y in zip(*(parts[i][s] for i,s in enumerate(row)))]

def cross_choices(ws):
    par = list(range(4))
    def root(i):
        while par[i] != i:
            i = par[i]
        return i
    out = []
    for (i,j),w in zip(ij,ws):
        ri,rj = root(i),root(j)
        if 0 < w < 5 and ri != rj:
            par[ri] = rj
            out.append(neck[w])
        else:
            out.append(masks[w])
    return out

seen = Counter()
passed = Counter()
classes = defaultdict(list)
for ts in combinations_with_replacement(range(4),4):
    D = [diag[i] for i in ts]
    d0,d1,d2,d3 = (x.bit_count() for x in D)
    for degree in range(max(d0,d1,d2,d3), 8):
        for a,b in product(range(6),repeat=2):
            c = degree-d0-a-b
            r,s,t = degree-d1-a, degree-d2-b, degree-d3-c
            if (r+s-t) % 2:
                continue
            f = (r+s-t)//2
            ws = (a,b,c,f,r-f,s-f)
            if min(ws) < 0 or max(ws) > 5:
                continue
            for cross in product(*cross_choices(ws)):
                seen[degree] += 1
                A = adjacency(D,cross)
                sig = signature(A,reps)
                if sig is None:
                    continue
                passed[degree] += 1
                h = graph(A)
                if not any(nx.is_isomorphic(h,g) for g,_,_ in classes[sig]):
                    classes[sig].append((h,tuple(D),tuple(cross)))

assert sum(seen.values()) == 281546
print("degree / generated / passed local tests:",
      [(d,seen[d],passed[d]) for d in range(8)], flush=True)

def marked(h,e):
    g = h.copy()
    nx.set_node_attributes(g,{i:int(i in e) for i in g},"end")
    return g

results = Counter()
for sig, records in sorted(classes.items()):
    for h,D,cross in records:
        if any(nx.is_isomorphic(h,g) for g in circs[sig]):
            results[sig[0],"circulant"] += 1
            continue
        roots = [(p*i,p*j+t) for i in range(4) for j in range(i,4)
                 for t in (range(1,3) if i == j else range(p))
                 if not h.has_edge(p*i,p*j+t)]
        assert len(roots)*5 == 190-h.number_of_edges()
        ref = marked(h,roots[0])
        if not all(nx.is_isomorphic(ref,marked(h,e),
                   node_match=lambda x,y:x["end"]==y["end"]) for e in roots[1:]):
            results[sig[0],"not edge-transitive"] += 1
            continue
        results[sig[0],"noncirculant edge-transitive"] += 1
        print("MATCHING TEST INPUT: H diagonal masks, upper cross masks,"
              " representative G edge:", D, cross, roots[0],
              "signature:", sig, flush=True)
print("Distinct classes after local tests:", sorted(results.items()), flush=True)
```
