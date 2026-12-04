```python
from itertools import combinations, permutations
from functools import lru_cache
from collections import Counter, defaultdict
import networkx as nx

def bits(s):
    while s:
        b = s & -s
        yield b.bit_length() - 1
        s ^= b

def graph(A):
    G = nx.empty_graph(len(A))
    G.add_edges_from((v,w) for v,a in enumerate(A) for w in bits(a) if v<w)
    return G

def g6(G):
    return nx.to_graph6_bytes(G, header=False).decode().strip()

# A claw's core neighbors must meet every maximum core set: otherwise
# its three leaves, the other center and that 9-set give 13 vertices.
# They are cofacial (contract the claw). No cofacial set of <=4 ports
# can hit all maximum sets: add a P3 inside the face and attach its ends
# to two consecutive groups of <=2 ports. HT on 27 vertices gives 11,
# requiring both ends AND a maximum core set avoiding all those ports.
#
# The tight core H has minimum degree 2: selecting a degree <=1 vertex
# leaves >=22 vertices and hence gives >=10. Its ports thus have only
# one free edge each; the two claws need disjoint sets of >=5 ports.
# Two ports cannot share a neighbor: they would be independent and
# deleting their closed neighborhoods leaves >=19 vertices, giving 2+8.
# Hence 10 <= t = number of ports <= 12, and t is even by parity.
#
# Port-induced components are singleton or paired ports. Suppressing
# them gives short (one internal port) or long (two internal ports)
# threads, with distinct cubic endpoints, no endpoint used twice.
# For a long thread a-p-q-b, a,b must share a neighbor: otherwise
# replace the thread by edge ab (keep ab if already present). The new
# 22-vertex graph is planar, triangle-free and subcubic. Its 9-set
# extends by p or q, impossible. The common neighbor is cubic, since
# neither a nor b can have a second port neighbor.
#
# Remove all ports, leaving J on c=24-t vertices. Every vertex of J
# has degree 2 or 3. With i short and j long threads, i+2j=t and J
# has b=c-2(i+j) degree-three vertices. Thus b is just 0, 2, or 4.

def cycle_parts(n, low=4):
    if n == 0:
        yield ()
    for z in range(low, n+1):
        for rest in cycle_parts(n-z, z):
            yield (z,) + rest

def compositions(n, k):
    if k == 1:
        yield (n,)
    else:
        for x in range(n+1):
            for r in compositions(n-x, k-1):
                yield (x,)+r

@lru_cache(None)
def kernels(b):
    def pair(stubs):
        if not stubs:
            yield ()
        else:
            for z in range(1,len(stubs)):
                e = (stubs[0]//3, stubs[z]//3)
                for rest in pair(stubs[1:z]+stubs[z+1:]):
                    yield (e,)+rest
    perms = list(permutations(range(b)))
    def image(E,p):
        return tuple(sorted(tuple(sorted((p[x],p[y]))) for x,y in E))
    labeled = {tuple(sorted(E)) for E in pair(tuple(range(3*b)))}
    return tuple((E, tuple(p for p in perms if image(E,p)==E))
                 for E in sorted(labeled) if all(E<=image(E,p) for p in perms))

def bases(c,b):
    # All J, including detached cycle components and disconnected kernels.
    for q in ([c] if b==0 else range(c-b+1)):
        for cycles in cycle_parts(q):
            def build(E, lengths):
                A = [0]*c
                def edge(v,w):
                    if v==w or A[v] & (1<<w):
                        return False
                    A[v] |= 1<<w
                    A[w] |= 1<<v
                    return True
                u = b
                for (v,w),r in zip(E,lengths):
                    path = (v, *range(u,u+r), w)
                    u += r
                    if not all(edge(x,y) for x,y in zip(path,path[1:])):
                        return
                for r in cycles:
                    for m in range(r):
                        assert edge(u+m,u+(m+1)%r)
                    u += r
                assert u==c
                if any(A[v]&A[w] for v in range(c) for w in bits(A[v]) if v<w):
                    return
                yield tuple(A)
            if not b:
                yield from build((),())
                continue
            for E,aut in kernels(b):
                for L in compositions(c-b-q,len(E)):
                    if any(x==y and r<3 for (x,y),r in zip(E,L)):
                        continue
                    if any(E[z]==E[z-1] and L[z]<L[z-1] for z in range(1,len(E))):
                        continue
                    sig = tuple((x,y,r) for (x,y),r in zip(E,L))
                    if any(tuple(sorted((min(p[x],p[y]),max(p[x],p[y]),r)
                                        for x,y,r in sig)) < sig for p in aut):
                        continue
                    yield from build(E,L)

def matchings(A,i,j):
    c = len(A)
    pool = sum(1<<v for v,a in enumerate(A) if a.bit_count()==2)
    near = [sum(1<<w for w in range(c) if w!=v and A[w]&A[v]) for v in range(c)]
    assert pool.bit_count()==2*(i+j)
    def rec(free, i, j, P):
        if not free:
            yield P
            return
        z = free & -free
        v = z.bit_length()-1
        rest = free^z
        if j:
            for w in bits(rest & near[v]):
                yield from rec(rest^(1<<w),i,j-1,P+((v,w,2),))
        if i:
            for w in bits(rest & ~A[v]):
                yield from rec(rest^(1<<w),i-1,j,P+((v,w,1),))
    yield from rec(pool,i,j,())

def maximal_masks(A):
    full = (1<<len(A))-1
    nonadj = [full & ~(a | 1<<v) for v,a in enumerate(A)]
    def bk(R,P,X):
        if not P:
            if not X:
                yield R
            return
        u = max(bits(P|X),key=lambda v:(P&nonadj[v]).bit_count())
        for v in bits(P & ~nonadj[u]):
            z=1<<v
            yield from bk(R|z,P&nonadj[v],X&nonadj[v])
            P ^= z
            X |= z
    return tuple(bk(0,full,0))

def alpha_test_data(A):
    S = maximal_masks(A)
    full = (1<<len(S))-1
    col = [sum(1<<h for h,s in enumerate(S) if s>>v&1) for v in range(len(A))]
    bare = [col[v] for v,a in enumerate(A) if a.bit_count()==3]
    return full,col,bare

def alpha_exceeds_nine(P,data):
    # For a choice S in J, each thread contributes a baseline of 1
    # counting endpoints and internal vertices together. Its bonus is
    # OR of endpoints for a long thread, AND for a short thread.
    # This score is monotone, so only maximal S in J are needed.
    full,col,bare = data
    threshold = 10-len(P)
    hit = [full]+[0]*threshold
    for f in bare + [(col[v]|col[w]) if r==2 else (col[v]&col[w]) for v,w,r in P]:
        for h in range(threshold,0,-1):
            hit[h] |= hit[h-1]&f
        if hit[-1]:
            return True
    return False

def restore(A,P):
    G=graph(A)
    n=len(A)
    for v,w,r in P:
        nx.add_path(G,(v,*range(n,n+r),w))
        n+=r
    assert n==32-8
    return G

def trans_data(G):
    A=tuple(sum(1<<w for w in G[v]) for v in range(24))
    maxima=[s for s in maximal_masks(A) if s.bit_count()==9]
    assert max(s.bit_count() for s in maximal_masks(A))==9
    ports=[v for v in range(24) if G.degree(v)==2]
    single=[]
    for r in (5,6):
        for T in combinations(ports,r):
            s=sum(1<<v for v in T)
            if any(not (m&s) for m in maxima) or any(t&s==t for t in single):
                continue
            G.add_edges_from((24,v) for v in T)
            ok=nx.check_planarity(G)[0]
            G.remove_node(24)
            if ok:
                single.append(s)
    pairs=[]
    for s,t in combinations(single,2):
        if s&t:
            continue
        G.add_edges_from((24,v) for v in bits(s))
        G.add_edges_from((25,v) for v in bits(t))
        ok=nx.check_planarity(G)[0]
        G.remove_nodes_from([24,25])
        if ok:
            pairs.append((s,t))
    return len(maxima),single,pairs

for t,i in ((12,0),(10,4),(10,2),(10,0)):
    j=(t-i)//2
    c=24-t
    b=c-2*(i+j)
    counts=Counter()
    seen=defaultdict(list)
    for A in bases(c,b):
        counts["J"]+=1
        data=None
        for P in matchings(A,i,j):
            counts["threadings"]+=1
            if data is None:
                data=alpha_test_data(A)
            if alpha_exceeds_nine(P,data):
                continue
            counts["alpha<=9"]+=1
            G=restore(A,P)
            key=(tuple(sorted(map(len,nx.connected_components(G)))),
                 nx.weisfeiler_lehman_graph_hash(G,iterations=4))
            if any(nx.is_isomorphic(G,F) for F in seen[key]):
                continue
            seen[key].append(G.copy())
            if not nx.check_planarity(G)[0]:
                continue
            counts["tight planar classes"]+=1
            m,T,B=trans_data(G)
            counts["cofacial minimal transversals"]+=len(T)
            counts["jointly planar pairs"]+=len(B)
            print("CORE",t,i,g6(G),"maximum sets",m,"transversals",list(map(hex,T)),
                  "pairs",[(hex(s),hex(z)) for s,z in B],flush=True)
    print("DONE ports/short/long/base-cubic",t,i,j,b,dict(counts),flush=True)
```
