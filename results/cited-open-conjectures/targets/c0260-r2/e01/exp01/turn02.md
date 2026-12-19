```python
# Reconstruct possible census members offline. Cut a 44-vertex graph across
# four edges. A spanning 2-factor on either side consists of cycles and paths.
# Its exact boundary data are the paired path ends, path-length parities, and
# the minimum number of odd internal cycles for those data.
import itertools as it
import time
from functools import lru_cache
from collections import Counter, defaultdict
import networkx as nx

start = time.monotonic()
P = nx.petersen_graph()
def numbered(g):
    return nx.convert_node_labels_to_integers(g, ordering="sorted")
def remove(g, vs):
    vs = set(vs)
    ends = [w for v in sorted(vs) for w in sorted(g[v]) if w not in vs]
    rem = sorted(set(g)-vs)
    return numbered(g.subgraph(rem)), tuple(rem.index(w) for w in ends)
def cut(g, a, b):
    h = g.copy()
    h.remove_edges_from((a,b))
    return h, tuple(a+b)
def connect(A,B,links):
    g,p = A
    h,q = B
    n = len(g)
    f = nx.disjoint_union(g,h)
    f.add_edges_from((p[i],n+q[j]) for i,j in links)
    return f, tuple(x for i,x in enumerate(p) if i not in {a for a,b in links}) + tuple(
        n+x for j,x in enumerate(q) if j not in {b for a,b in links})

# Ignore entries with >2 closed odd cycles: future joins cannot remove one.
def profile(g,p):
    adj = [sum(1<<w for w in g[v]) for v in range(len(g))]
    full = (1<<len(g))-1
    best = {}
    def match(mask, edges):
        if not mask:
            yield edges
            return
        s = mask & -mask
        u = s.bit_length()-1
        ns = adj[u] & mask
        while ns:
            t = ns & -ns
            ns ^= t
            yield from match(mask^s^t, edges+[(u,t.bit_length()-1)])
    for inactive in ((), *it.combinations(range(4),2), (0,1,2,3)):
        exc = [p[i] for i in inactive]
        if len(set(exc)) != len(exc):
            continue
        active = [i for i in range(4) if i not in inactive]
        for m in match(full^sum(1<<v for v in exc), []):
            adj2 = adj.copy()
            for u,v in m:
                adj2[u] ^= 1<<v
                adj2[v] ^= 1<<u
            seen = set()
            paths = []
            odd = 0
            for u in range(len(g)):
                if u in seen:
                    continue
                stack = [u]
                seen.add(u)
                comp = set()
                while stack:
                    v = stack.pop()
                    comp.add(v)
                    ns = adj2[v]
                    while ns:
                        t = ns & -ns
                        ns ^= t
                        w = t.bit_length()-1
                        if w not in seen:
                            seen.add(w)
                            stack.append(w)
                ends = [i for i in active if p[i] in comp]
                if ends:
                    assert len(ends)==2
                    paths.append((*ends,(len(comp)-1)%2))
                else:
                    odd += len(comp)%2
            key = tuple(sorted(paths))
            if odd <= 2:
                best[key] = min(best.get(key,3),odd)
    return tuple(sorted(best.items()))

def orient(sig, perm):
    return tuple(sorted((tuple(sorted((min(perm[i],perm[j]),max(perm[i],perm[j]),b)
                                       for i,j,b in paths)),v) for paths,v in sig))
perms = list(it.permutations(range(4)))

@lru_cache(None)
def pathjoin(a,b,closed):
    # Input path lengths count internal edges. Each join adds one edge.
    edges = list(a)+[(4+i,4+j,k) for i,j,k in b]
    links = ((0,4),(1,5),(2,6),(3,7)) if closed else ((2,4),(3,5))
    active = {i for x,y,k in edges for i in (x,y)}
    for x,y in links:
        if (x in active)!=(y in active):
            return None
        if x in active:
            edges.append((x,y,1))
    out = {0:0,1:1,6:2,7:3} if not closed else {}
    parent = list(range(8))
    def root(x):
        while parent[x]!=x:
            x=parent[x]
        return x
    for x,y,k in edges:
        parent[root(x)] = root(y)
    paths = []
    odd = 0
    for r in {root(i) for i in active}:
        ends = sorted(out[i] for i in active if root(i)==r and i in out)
        parity = sum(k for x,y,k in edges if root(x)==r)%2
        if ends:
            assert len(ends)==2
            paths.append((*ends,parity))
        else:
            odd += parity
    return tuple(sorted(paths)),odd

def cat(a,b):
    best = {}
    for p,x in a:
        for q,y in b:
            if x+y>2:
                continue
            r = pathjoin(p,q,False)
            if r is not None and x+y+r[1]<=2:
                best[r[0]] = min(best.get(r[0],3),x+y+r[1])
    return tuple(sorted(best.items()))

def possible_low(a,b):
    for p,x in a:
        for q,y in b:
            if x+y<=2:
                r = pathjoin(p,q,True)
                if r is not None and x+y+r[1]<=2:
                    return True
    return False

# Store boundary-equivalent rooted poles once; this is a search for witnesses,
# not a census count. Prioritize pieces built entirely from Petersen fragments.
base = defaultdict(dict)
def add(pole,tag):
    g,p = pole
    s = profile(g,p)
    for perm in perms:
        key = orient(s,perm)
        if key not in base[len(g)]:
            ports = tuple(p[perm.index(i)] for i in range(4))
            base[len(g)][key] = (g,ports,tag)
I = remove(P,(0,1))
T = remove(P,(0,1,2))
add(I,"I")
for a,b in it.combinations(P.edges(),2):
    if len(set(a+b))==4:
        add(cut(P,a,b),"H")
single = (nx.empty_graph(1),(0,0,0))
for i,j in it.combinations(range(5),2):
    if T[1][i]!=T[1][j]:
        add(connect(T,single,[(i,0),(j,1)]),"T+v")
for left in it.combinations(range(5),3):
    for right in it.permutations(range(5),3):
        add(connect(T,T,list(zip(left,right))),"TT")
add((nx.path_graph(2),(0,0,1,1)),"edge")
add((nx.cycle_graph(4),(0,1,2,3)),"square")
print("Oriented base profile counts:", {n:len(v) for n,v in base.items()}, flush=True)

# Build linear chains, preserving the four boundary labels. Close two chains
# by four links. Every positive oddness screen is followed by an actual cut test.
dp = defaultdict(dict)
def graph6(g):
    return nx.to_graph6_bytes(g,header=False).strip().decode()
def cyclic4(g):
    # In a simple cubic graph a cut of size <=3 with cycles on both
    # sides survives deletion of a disjoint pair of edges from the cycles:
    # equivalently, contract two disjoint cycle-side edges and use min cuts.
    # Instead, remove at most two edges, then check every remaining bridge.
    es = list(g.edges())
    for e,f in it.combinations(es,2):
        h = g.copy()
        h.remove_edges_from((e,f))
        bridges = list(nx.bridges(h))
        for cutset in [()] + [(b,) for b in bridges]:
            h.remove_edges_from(cutset)
            if sum(h.subgraph(c).number_of_edges()>=len(c)
                   for c in nx.connected_components(h))>=2:
                return False
            h.add_edges_from(cutset)
    return True

ans = []
nchecked = 0
npositive = 0
for n in range(2,35,2):
    dp[n].update(base[n])
    for m in sorted(base):
        if m>=n or not base[m] or not dp[n-m]:
            continue
        for a,(g,p,t) in dp[n-m].items():
            for b,(h,q,u) in base[m].items():
                s = cat(a,b)
                if s not in dp[n]:
                    f,r = connect((g,p),(h,q),[(2,0),(3,1)])
                    dp[n][s] = (f,r,t+"-"+u)
    if n>=22 and 44-n in dp:
        for a,(g,p,t) in dp[n].items():
            for b,(h,q,u) in dp[44-n].items():
                nchecked += 1
                if possible_low(a,b):
                    continue
                npositive += 1
                f,_ = connect((g,p),(h,q),list(enumerate(range(4))))
                if not all(d==3 for _,d in f.degree()) or not nx.is_connected(f):
                    continue
                if any(nx.is_isomorphic(f,z) for z in ans):
                    continue
                # A nontrivial 2/3 cut often isolates a short gadget. Reject
                # such graphs cheaply before the exhaustive check.
                if nx.edge_connectivity(f)<3:
                    continue
                if cyclic4(f):
                    ans.append(f)
                    print("WITNESS",len(ans),repr(graph6(f)),t,"/",u,flush=True)
                    if len(ans)>=8:
                        break
            if len(ans)>=8:
                break
    print("order",n,"profiles",len(dp[n]),"joins",nchecked,"screen positives",npositive,
          "witnesses",len(ans),"seconds",round(time.monotonic()-start,1),flush=True)
    if len(ans)>=8 or time.monotonic()-start>235:
        break
```
