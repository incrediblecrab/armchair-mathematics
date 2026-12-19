```python
from itertools import combinations
from collections import Counter, defaultdict
import networkx as nx

def bits(x):
    while x:
        b = x & -x
        yield b.bit_length() - 1
        x ^= b

def has_edge(a, S):
    return any(a[i] & S for i in bits(S))

def triangles(a):
    return [sum(1 << x for x in t) for t in combinations(range(len(a)), 3)
            if all(a[i] >> j & 1 for i, j in combinations(t, 2))]

def saturated(a):
    return all(a[i] >> j & 1 or has_edge(a, a[i] & a[j])
               for i, j in combinations(range(len(a)), 2))

def colorings(a, omit=-1):
    n = len(a)
    c = [-1]*n
    active = set(range(n)) - {omit}
    def visit(left, used):
        if not left:
            yield tuple(c)
            return
        def forbidden(i):
            return {c[j] for j in bits(a[i]) if c[j] >= 0}
        i = max(left, key=lambda x: (len(forbidden(x)), a[x].bit_count(), -x))
        f = forbidden(i)
        for k in range(min(used+1, 3)):
            if k not in f:
                c[i] = k
                yield from visit(left-{i}, max(used, k+1))
                c[i] = -1
    yield from visit(active, 0)

def gx(a):
    g = nx.Graph()
    g.add_nodes_from(range(len(a)))
    g.add_edges_from((i,j) for i in range(len(a)) for j in bits(a[i]) if i < j)
    return g

def g6(a):
    return nx.to_graph6_bytes(gx(a), header=False).decode().strip()

def new_iso(a, store):
    g = gx(a)
    d = dict(g.degree())
    sig = tuple(sorted((d[i], tuple(sorted(d[j] for j in g[i]))) for i in g))
    if any(nx.is_isomorphic(g,h) for h in store[sig]):
        return False
    store[sig].append(g)
    return True

# Every saturated 8-base arises by extending an atlas 7-base. Its new
# vertex must have a maximal triangle-free neighborhood in that base.
sat8 = []
seen = defaultdict(list)
for h in nx.graph_atlas_g():
    if len(h) != 7:
        continue
    a = tuple(sum(1 << j for j in h[i]) for i in range(7))
    if any(has_edge(a, a[i]&a[j]) for i,j in h.edges()):
        continue
    tri = triangles(a)
    tf = {S for S in range(128) if all(S&t != t for t in tri)}
    for S in sorted(tf):
        if any((S|1<<j) in tf for j in bits(127^S)):
            continue
        b = tuple(a[i] | ((S>>i&1)<<7) for i in range(7)) + (S,)
        if saturated(b) and new_iso(b, seen):
            sat8.append(b)

# Enumerate all non-3-colorable spanning subgraphs, not just saturated
# ones. A non-3-colorable graph stays so all the way up to a saturation.
hard_sat = [a for a in sat8 if next(colorings(a), None) is None]
todo = list(hard_sat)
hard = []
seen = defaultdict(list)
while todo:
    a = todo.pop()
    if not new_iso(a, seen) or next(colorings(a), None) is not None:
        continue
    hard.append(a)
    for i in range(8):
        for j in bits(a[i] & ~((1<<(i+1))-1)):
            b = list(a)
            b[i] ^= 1<<j
            b[j] ^= 1<<i
            todo.append(tuple(b))

# Exact obstruction to the proposed global Gram: in a triangle, the
# three vectors sum to zero. Tips of two triangles sharing an edge
# must therefore coincide, also after contracting earlier forced pairs.
def gram_conflict(a):
    while True:
        merge = None
        for i,j in combinations(range(len(a)), 2):
            if a[i] >> j & 1:
                common = list(bits(a[i] & a[j]))
                if len(common) >= 2:
                    merge = common[:2]
                    break
        if merge is None:
            return False
        u,v = merge
        if a[u] >> v & 1:
            return True
        f = [u if i == v else i-(i>v) for i in range(len(a))]
        b = [0]*(len(a)-1)
        for i in range(len(a)):
            for j in bits(a[i]):
                b[f[i]] |= 1<<f[j]
        a = tuple(b)

print("8-base saturations:", len(sat8), "non-3-colorable:", len(hard_sat))
print("All non-3-colorable 8-bases by edge count:",
      sorted(Counter(sum(x.bit_count() for x in a)//2 for a in hard).items()))
print("Global Gram provably infeasible / undecided among non-3-colorable:",
      Counter("infeasible" if gram_conflict(a) else "undecided" for a in hard))

# Slice w_v=min_i w_i. Write w=t*1+x with x_v=0. Fit a rational
# Gram Y_ij=p_i.p_j-1/3, with p_i pure colors except at v.
# M=K^4*(4J-9(A+Y)^{entrywise 2}). For fixed t the bound-and-clique
# rule leaves x on a clique, where M[x,x]=0. The remaining margin is
# t^2 sum(M)+2t sum_i x_i rowsum_i(M). Thus the sign test below is
# necessary AND sufficient for this Y on the whole slice. A successful
# Y attains max U_Y=4/9 at t=0, x=e_i. Since Y_ij>=-1/3, deleting
# any edge only improves the very same upper certificate.
def min_slice(a, v, K=6):
    n = len(a)
    for c in colorings(a, v):
        for k0 in range(K+1):
            for k1 in range(K+1-k0):
                p = (k0,k1,K-k0-k1)
                def dot(i,j):
                    if i==v and j==v:
                        return sum(z*z for z in p)
                    if i==v:
                        return K*p[c[j]]
                    if j==v:
                        return K*p[c[i]]
                    return K*K*int(c[i]==c[j])
                rows = [sum(4*K**4 -
                            (K*K*(3*(a[i]>>j&1)-1)+3*dot(i,j))**2
                            for j in range(n)) for i in range(n)]
                if sum(rows)>=0 and all(z>=0 for i,z in enumerate(rows) if i!=v):
                    return c,p
    return None

tot = Counter()
for a in sorted(hard_sat, key=g6):
    fails = [v for v in range(8) if min_slice(a,v) is None]
    print("saturation",g6(a),"unresolved minimum cells",fails)
    tot["certified slices"] += 8-len(fails)
    tot["unresolved slices"] += len(fails)
    tot["whole simplices"] += not fails
print(dict(tot))
```
