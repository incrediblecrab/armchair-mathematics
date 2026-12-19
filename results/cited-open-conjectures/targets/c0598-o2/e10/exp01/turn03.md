```python
from itertools import combinations, combinations_with_replacement, permutations
from collections import Counter
import networkx as nx

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length() - 1
        m ^= b

def p6(g):
    def extend(u, allowed, left):
        nb = g[u] & allowed
        return bool(nb) if left == 1 else any(
            extend(w, allowed & ~g[u], left-1) for w in bits(nb))
    return any(extend(u, ((1 << len(g))-1) ^ (1 << u), 5)
               for u in range(len(g)))

def comps(g, m):
    while m:
        q = todo = m & -m
        while todo:
            u = (todo & -todo).bit_length()-1
            todo &= todo-1
            new = g[u] & m & ~q
            q |= new
            todo |= new
        yield q
        m ^= q

# Two touching X vertices i,j: move both mobile cops from x onto i,j.
# The robber must now be in some U component of C-(A_i union A_j).
# Every boundary vertex is complete to U, by the pendant-path argument.
# If one cop covers the boundary, hold it and bring the other to a boundary
# vertex. Otherwise select private boundary vertices a (i only), b (j only).
# Check exhaustively that simultaneous i->a,j->b dominates EVERY reply from
# r in U. A potential undominated reply z must miss both a and b.
def local_obstruction():
    # 0=v,1=x,2=i,3=j,4=r,5=a,6=b,7=z.  Test distinct z in C;
    # passing cannot evade, since a and b are both adjacent to r.
    for sig in range(4):
        hist = Counter()
        for ij in (0,1):
            for ab in (0,1):
                g = [0]*8
                edges = [(0,1),(1,2),(1,3),(2,5),(3,6),(4,5),(4,6),(4,7)]
                edges += ([(2,3)] if ij else []) + ([(5,6)] if ab else [])
                edges += [(2+j,7) for j in range(2) if sig >> j & 1]
                for u,w in edges:
                    g[u] |= 1<<w
                    g[w] |= 1<<u
                hist[p6(g)] += 1
        print("private-boundary attack: z signature, P6-free, contains P6:",
              sig,hist[False],hist[True])
        assert hist[False] == 0

def copwin(g):
    m = (1<<len(g))-1
    while m.bit_count()>1:
        for u in bits(m):
            pu = (g[u] | (1<<u)) & m
            if any(not (pu & ~(g[w] | (1<<w))) for w in bits(m ^ (1<<u))):
                m ^= 1<<u
                break
        else:
            return False
    return True

def graph(g, masks, E):
    n,t = len(g),len(masks)
    x,v = n+t,n+t+1
    h = g[:] + [0]*(t+2)
    def edge(u,w):
        h[u] |= 1<<w
        h[w] |= 1<<u
    edge(x,v)
    for k,S in enumerate(masks):
        edge(x,n+k)
        for u in bits(S): edge(n+k,u)
    for l,(i,j) in enumerate(combinations(range(t),2)):
        if E>>l&1: edge(n+i,n+j)
    return h

def exitgame(h,n,t):
    # A safe arrival anywhere in T is an immediate robber win, regardless
    # of whether the rest of the 17-vertex core would in fact allow escape.
    # The third cop remains on v. Only C and T are legal robber vertices.
    p = len(h)
    P = [s | (1<<u) for u,s in enumerate(h)]
    C = (1<<n)-1
    T = ((1<<t)-1)<<n
    pairs = list(combinations_with_replacement(range(p),2))
    idx = {ab:k for k,ab in enumerate(pairs)}
    moves = [sorted({idx[tuple(sorted((u,w)))] for u in bits(P[a])
                     for w in bits(P[b])}) for a,b in pairs]
    safe = [(C|T) & ~(P[a]|P[b]) for a,b in pairs]
    R = safe[:]
    start = idx[n+t,n+t]
    while R[start] & C:
        reach = []
        for m in R:
            z = m
            for u in bits(m): z |= h[u]
            reach.append(z)
        F = []
        for k,m in enumerate(R):
            keep = m & C
            for j in moves[k]:
                keep &= reach[j]
                if not keep: break
            F.append(keep | (m&T))
        if F == R: break
        R = F
    return R[start] & C

def run():
    local_obstruction()
    rows = Counter()
    samples = {}
    for F in nx.graph_atlas_g():
        n = len(F)
        if not 4<=n<=5 or not nx.is_connected(F): continue
        g = [sum(1<<w for w in F[u]) for u in range(n)]
        if copwin(g): continue
        full = (1<<n)-1
        wit = {}
        for S in range(1,full):
            if not 2<=S.bit_count()<=5: continue
            qs = []
            for Q in comps(g,full ^ S):
                if any((g[a]&Q) not in (0,Q) for a in bits(S)): break
                B = sum(1<<a for a in bits(S) if g[a]&Q)
                if B and all(B & ~(g[a] | (1<<a)) for a in bits(B)):
                    qs.append((Q,B))
            else:
                if qs: wit[S] = qs
        autos = list(nx.algorithms.isomorphism.GraphMatcher(F,F).isomorphisms_iter())
        maps = [{S:sum(1<<f[u] for u in bits(S)) for S in wit} for f in autos]
        for t in (3,4,5):
            edges = list(combinations(range(t),2))
            ei = {e:k for k,e in enumerate(edges)}
            for M in combinations_with_replacement(sorted(wit),t):
                if any(g[u].bit_count()+sum(S>>u&1 for S in M)>6 for u in range(n)):
                    continue
                if any(tuple(sorted(f[S] for S in M)) < M for f in maps): continue
                # For a fixed i,Q,r, record the alternatives j for each a.
                tests = []
                for i,S in enumerate(M):
                    opts = set()
                    for Q,B in wit[S]:
                        for r in bits(Q):
                            masks = tuple(sorted(set(
                                sum(1<<j for j,T in enumerate(M)
                                    if (T>>r&1) and not (T>>a&1))
                                for a in bits(B))))
                            if 0 not in masks: opts.add(masks)
                    if not opts: break
                    tests.append(opts)
                if len(tests)!=t: continue
                rows[n,t,'mask_orbits'] += 1
                # E=0 is the most robber-friendly graph for the safe-exit
                # game: X-X moves can only help cops before escape to X.
                # Test P6 on the ACTUAL graph with E, not on this relaxation.
                loose = bool(exitgame(graph(g,M,0),n,t))
                rows[n,t,'mask_orbits_loose_win_for_robber'] += loose
                stab = []
                for pi in permutations(range(t)):
                    if any(all(f[M[u]]==M[pi[u]] for u in range(t)) for f in maps):
                        stab.append([ei[tuple(sorted((pi[u],pi[w])))] for u,w in edges])
                skip = set()
                for E in range(1<<len(edges)):
                    if E in skip: continue
                    for perm in stab:
                        skip.add(sum(1<<perm[j] for j in bits(E)))
                    adj = [0]*t
                    for j in bits(E):
                        u,w = edges[j]
                        adj[u] |= 1<<w
                        adj[w] |= 1<<u
                    if any(1+M[i].bit_count()+adj[i].bit_count()>6 for i in range(t)):
                        continue
                    if not all(any(all(z & ~adj[i] for z in opt) for opt in tests[i])
                               for i in range(t)): continue
                    h = graph(g,M,E)
                    if p6(h): continue
                    rows[n,t,'rooted_two_reply'] += 1
                    if loose and (not E or exitgame(h,n,t)):
                        rows[n,t,'safe_exit_survivors'] += 1
                        samples.setdefault((n,t),(nx.to_graph6_bytes(F,header=False).strip(),M,E))
    for n in (4,5):
        for t in (3,4,5):
            print("|C|, touching X, mask orbits, loose survivors, P6-free rooted two-reply, safe-exit survivors:",
                  n,t,*[rows[n,t,s] for s in ('mask_orbits','mask_orbits_loose_win_for_robber',
                                               'rooted_two_reply','safe_exit_survivors')])
    print("first survivors (C graph6, ordered masks on C, lex pair edge mask on touching X):",samples)
run()
```
