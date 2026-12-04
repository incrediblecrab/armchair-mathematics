```python
from collections import Counter
from functools import cache
from itertools import combinations
from math import factorial, prod
import networkx as nx

codes = """LqMB?K??G@?A?B LqMB?K??G@AA?B LqMB?K??G`@A?B LqMB?KO?G?`C?B
LqK?GIA?Z??Q?B LqK?GIA?YGCO?B LqK?GIA?YGAO?B LqK?GIA?YCCA?B LqK?GIA?YCA_?B
LqK?KHA?XGAO?B LqK?KHA?XG@O?B LqM?I?a?Wa@A?B LqM?G`A?XG@O?B LqM?G`A?XG@A?B
LpQOX?Q?YA@A?B""".split()
n = 13
F = (1 << n) - 1
totals = Counter()
examples = {}
path_weights = Counter()

def mask(xs):
    return sum(1 << x for x in xs)

def members(s):
    while s:
        b = s & -s
        yield b.bit_length()-1
        s ^= b

def exact(G, T):
    T = set(T)
    return max((sum(3*(x < n) + (x in T) for x in I), tuple(sorted(I)))
               for I in nx.find_cliques(nx.complement(G)))

def search(code):
    H = nx.from_graph6_bytes(code.encode())
    N = [mask(H[i]) for i in range(n)]
    alpha = bytearray(1 << n)
    for m in range(1, F+1):
        b = m & -m
        r = m ^ b
        alpha[m] = max(alpha[r], 1+alpha[r & ~N[b.bit_length()-1]])
    assert alpha[F] == 5 and nx.check_planarity(H)[0]
    assert max(map(int.bit_count, N)) <= 3 and not any(nx.triangles(H).values())
    five = [s for s in range(F+1) if s.bit_count() == alpha[s] == 5]
    old = [mask(i for i,s in enumerate(five) if s & (1 << v)) for v in range(n)]
    ports = [v for v in H if H.degree(v) < 3]
    rooms = tuple(mask(v for v in ports if 3-H.degree(v) >= t) for t in (1,2,3))
    opts = []
    for r in range(4):
        for S in combinations(ports,r):
            s = mask(S)
            if alpha[s] != r:
                continue
            G = H.copy()
            G.add_node(n)
            G.add_edges_from((n,i) for i in S)
            if nx.check_planarity(G)[0]:
                opts.append((s, mask(i for i,m in enumerate(five) if not m & s)))

    def build(A, E):
        G = H.copy()
        G.add_nodes_from(range(n,n+len(A)))
        G.add_edges_from((n+j,i) for j,s in enumerate(A) for i in members(s))
        G.add_edges_from((n+i,n+j) for i,j in E)
        return G

    @cache
    def planar(A,E):
        return nx.check_planarity(build(A,E))[0]

    counts = Counter()
    for k in range(5):
        # A concrete upper bound on the minimum alpha_w: choose marks
        # covered by two disjoint edges on a single legal path extension.
        G = H.copy()
        nx.add_path(G, [ports[0], *range(n,n+k)])
        for O in combinations(range(n),4-k):
            T = O + tuple(range(n,n+k))
            if any(G.has_edge(T[0],T[j]) and G.has_edge(*[T[h] for h in range(1,4) if h != j])
                   for j in range(1,4)):
                w,I = exact(G,T)
                assert w <= 17
                path_weights[k,w] += 1
                break
        else:
            raise AssertionError(("no two-edge example",code,k))

        for O in combinations(range(n),4-k):
            bad0 = sum(bool(old[x] & old[y]) for x,y in combinations(O,2))
            if bad0 > 1:
                continue
            options = [(s,sup,sum(bool(sup & old[v]) for v in O)) for s,sup in opts]
            options = [opt for opt in options if bad0+opt[2] <= 1]

            def rec(start, A, supports, room, forced, required):
                j = len(A)
                if j == k:
                    # Only new-new edges between marks with intersecting
                    # supports matter. Removing other new-new edges cannot
                    # change the six pair tests and preserves legality.
                    multiplicity = factorial(k)//prod(factorial(c) for c in Counter(A).values())
                    variants = [(required,forced)]
                    if forced == 0:
                        variants += [(required[:i]+required[i+1:],1) for i in range(len(required))]
                    for E,bad in variants:
                        D = [0]*k
                        for x,y in E:
                            D[x] |= 1 << y
                            D[y] |= 1 << x
                        if any(D[i].bit_count()+A[i].bit_count() > 3 for i in range(k)):
                            continue
                        if any(D[x] & D[y] for x,y in E):
                            continue
                        ok = planar(A,E)
                        counts[k,bad,ok] += multiplicity
                        key = (k,bad,ok)
                        if key not in examples:
                            G = build(A,E)
                            T = O + tuple(range(n,n+k))
                            closed = [s | (1 << v) for v,s in enumerate(N)] + list(A)
                            pv = tuple(None if G.has_edge(x,y) else
                                       int(x<n)+int(y<n)+alpha[F & ~(closed[x] | closed[y])]
                                       for x,y in combinations(T,2))
                            w,I = exact(G,T)
                            assert pv.count(5) == bad and (w <= 16) == (bad == 0)
                            examples[key] = (code, tuple(tuple(members(s)) for s in A), E, T, pv, w, I)
                    return

                for t in range(start,len(options)):
                    s,sup,oldbad = options[t]
                    f = forced+oldbad
                    if f > 1 or s & ~room[0]:
                        continue
                    req = list(required)
                    for i,(a,u) in enumerate(zip(A,supports)):
                        if not (sup & u):
                            continue
                        if (a & s) or a.bit_count() == 3 or s.bit_count() == 3:
                            f += 1
                        else:
                            req.append((i,j))
                    if f > 1:
                        continue
                    r0,r1,r2 = room
                    nr = ((r0 & ~s) | (r1 & s), (r1 & ~s) | (r2 & s), r2 & ~s)
                    rec(t,A+(s,),supports+(sup,),nr,f,tuple(req))

            rec(0,(),(),rooms,bad0,())
    totals.update(counts)
    print(code, "five-sets",len(five),"single neighborhoods",len(opts),
          "reduced labeled counts (planar zero, nonplanar zero, planar one, nonplanar one)",
          [tuple(counts[k,b,p] for b,p in [(0,True),(0,False),(1,True),(1,False)]) for k in range(5)],
          flush=True)
    planar.cache_clear()

for code in codes:
    search(code)
print("totals by (new marks, compatible pairs, planar):",sorted(totals.items()))
print("two-disjoint-edge examples by (new marks, exact alpha_w):",sorted(path_weights.items()))
print("representatives: (core graph6, new neighborhoods, new-new edges with local indices,"
      " marks, six pair values, alpha_w, maximizing set)")
for key,example in sorted(examples.items()):
    print(key,example)
```
