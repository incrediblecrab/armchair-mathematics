```python
from math import comb
from time import monotonic
from collections import Counter
import numpy as np
import networkx as nx

def L(m, r):
    return sum(comb(m, i) for i in range(r + 1))

def K(m, t):
    if not t:
        return 1 << m
    r, e = divmod(m - t, 2)
    return (1 << e) * L(t + 2*r, r)

def product(n, p, q):
    return max(K(m, p)*K(n-m, q) for m in range(p, n-q+1))

C = {(a,b): 2*L(8,4-a)*L(8,4-b) for a in range(5) for b in range(5)}
C[4,4] = 0
C[3,3] = 147
B = product(25,4,4)
def weight():
    return sum(comb(4,a)*comb(4,b)*v for (a,b),v in C.items())
C[4,0] += B+1-weight()
assert weight() == B+1
print("B, candidate weight, candidate rows a=0..4, columns b=0..4:",
      B, weight(), [[C[a,b] for b in range(5)] for a in range(5)], flush=True)

# Passing even these strengthened rows suffices to pass the proper slice cuts.
# Their product RHS is NOT used as an upper bound in any infeasibility proof.
bad = []
rows = 0
for i in range(5):
    for j in range(5):
        if i+j == 0:
            continue
        for u in range(i+1):
            for v in range(j+1):
                rows += 1
                lhs = sum(comb(4-i,x)*comb(4-j,y)*C[x+u,y+v]
                          for x in range(5-i) for y in range(5-j))
                rhs = product(25-i-j,4-i+2*u,4-j+2*v)
                if lhs > rhs:
                    bad.append((i,j,u,v,lhs,rhs))
print("proper rows tested, violations:", rows, bad, flush=True)

d = 17
S = np.arange(1 << d, dtype=np.int32)
J = np.arange(d+1, dtype=np.int16)
P = np.zeros((len(S),d+1),dtype=np.int16)
for j in range(d):
    P[:,j+1] = P[:,j]+((S >> j)&1)
peak = (2*P-J).max(axis=1)
def layer(a,b):
    return S[peak >= np.maximum(2*a,2*P[:,-1]+2*b-d)]

def passes(x,a,b, ys,c,e):
    return (P[x]+P[ys]-J).max(axis=1) >= np.maximum(
        a+c, P[x,-1]+P[ys,-1]+b+e-d)

def pack(v):
    return int.from_bytes(np.packbits(v,bitorder="little").tobytes(),"little")

def bits(m):
    while m:
        t = m & -m
        yield t.bit_length()-1
        m ^= t

lo = layer(4,0)
full = (1 << len(lo))-1
deadline = monotonic()+235

def high_graph(layers):
    V = [(int(x),a,b) for a,b in layers for x in layer(a,b)]
    G = nx.Graph()
    G.add_nodes_from(range(len(V)))
    for i,(x,a,b) in enumerate(V):
        for j,(y,c,e) in enumerate(V[:i]):
            if int((P[x]+P[y]-J).max()) >= max(a+c,int(P[x,-1]+P[y,-1])+b+e-d):
                G.add_edge(i,j)
    nbr = [pack(passes(x,a,b,lo,4,0)) for x,a,b in V]
    return V, G, nbr

def cross_cap(layers, quotas):
    # Enumerate maximal HIGH cliques. Within EACH such clique consider subsets,
    # not just the maximal clique itself: extra high vertices can cost low ones.
    V,G,nbr = high_graph(layers)
    best = -1
    bestmask = besthigh = None
    nmax = nodes = 0
    for Q in nx.find_cliques(G):
        if monotonic() > deadline:
            raise TimeoutError
        nmax += 1
        by = {}
        for i in Q:
            by.setdefault(nbr[i], []).append(i)
        groups = sorted(by.items(),key=lambda z:(-len(z[1]),-z[0].bit_count()))
        weights = [tuple(sum(V[i][1:] == k for i in g) for k in layers)
                   for _,g in groups]
        tail = [tuple(0 for _ in layers)]
        for w in reversed(weights):
            tail.append(tuple(x+y for x,y in zip(tail[-1],w)))
        tail.reverse()
        if any(x<y for x,y in zip(tail[0],quotas)):
            continue

        def visit(t, need, low, chosen):
            nonlocal best,bestmask,besthigh,nodes
            nodes += 1
            if nodes % 2048 == 0 and monotonic() > deadline:
                raise TimeoutError
            if low.bit_count() <= best or any(x>y for x,y in zip(need,tail[t])):
                return
            if not any(need):
                best,bestmask,besthigh = low.bit_count(),low,chosen
                return
            m,g = groups[t]
            nxt = tuple(max(0,x-y) for x,y in zip(need,weights[t]))
            if nxt != need:
                visit(t+1,nxt,low&m,chosen+tuple(g))
            if low&m != low or nxt == need:
                visit(t+1,need,low,chosen)
        visit(0,quotas,full,())
    print("high layers, demands, maximal high cliques, DFS nodes, exact cross cap:",
          layers,quotas,nmax,nodes,best,flush=True)
    if best < 0:
        return best
    # The cap ignores low-low conflicts. Test whether the entire maximizing low
    # pool is in fact a clique; the first eight bits compress to their count
    # because a (4,0)-(4,0) pair needs a witness prefix of length at least 8.
    pool = lo[list(bits(bestmask))] if bestmask else lo[:0]
    reps = {}
    for y in pool:
        reps.setdefault((int(P[y,8]),int(y)>>8),int(y))
    ys = np.array(list(reps.values()),dtype=np.int32)
    exact = all(passes(x,4,0,ys,4,0).all() for x in ys)
    print("maximizing pool is a low clique:",exact,
          "high witness (mask,a,b):",[V[i] for i in besthigh],flush=True)
    return best

try:
    h = C[3,4]
    goal = C[4,0]
    cap = cross_cap([(3,4)],(h,))
    if cap < goal:
        print("certified two-layer conflict: C34 >=",h,"and C40 >=",cap+1,flush=True)
        for k in range(h-1,0,-1):
            c = cross_cap([(3,4)],(k,))
            if c >= goal:
                break
            print("weakened high demand still excludes candidate:",k,c,flush=True)
    else:
        cap = cross_cap([(3,4),(4,3)],(h,C[4,3]))
        if cap < goal:
            print("certified joint conflict with C40 >=",cap+1,flush=True)
        else:
            print("cross cap alone does not exclude candidate; low-low edges may matter")
except TimeoutError:
    print("TIME LIMIT: unfinished quota searches unresolved")
```
