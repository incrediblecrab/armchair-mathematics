```python
from itertools import combinations
from functools import lru_cache
from collections import Counter

# Independent enumeration for the surviving pair of paths. Use the planted
# cut at root 0. Saturation at root 5 forces its fixed-edge cut to be
# reversal-symmetric: the sides at its adjacent nonfixed edge are partners,
# and the uncovered vertices at the two root endpoints are partners too.
# Thus its separator also contains both fixed terminals. In D-{s,t} the
# intersection of the two tail sides has no outgoing arc: each fixed tail
# lies outside the other tail side (its own edge cannot cross that cut).
# Strong connectivity forces the intersection empty, so root 5's cut is
# exactly the reverse block partition. Only the two fixed arcs cross blocks.
#
# At either root c the next X is tau(V - (Y_c U {c} U N_nonheavy(c))).
# This X contains both terminals and otherwise only vertices in the block
# opposite c. The exceptional next arc ends in that opposite block. Hence
# all ordinary successors of either terminal in c's block must lie in the
# two-vertex separator at the next edge. Apply this bound in both blocks.
I = range(10)
V = range(18)
full = (1 << 18) - 1
parent = (0,0,1,2,3,5,5,6,7,8)
deg = (2,2,2,2,1)*2
def bits(xs):
    return sum(1 << x for x in xs)
def indices(b):
    while b:
        h = b & -b
        yield h.bit_length()-1
        b -= h

@lru_cache(None)
def matrices(rows, demands):
    # All simple Q->Q row masks in one block, with prescribed column sums.
    res = []
    def visit(i, d, m):
        if i == len(rows):
            if not any(d):
                res.append(tuple(m))
            return
        avail = [j for j in range(len(rows)) if j != i and d[j]]
        for cols in combinations(avail, 4-deg[rows[i]]):
            rem = list(d)
            for j in cols:
                rem[j] -= 1
            if all(x <= len(rows)-i-1 for x in rem):
                visit(i+1, rem, m+[bits(rows[j] for j in cols)])
    visit(0, demands, [])
    return res

stages = Counter()
byterm = Counter()
forest = Counter()
graphcounts = Counter()
depths = Counter()
all_dels = [0]+[1<<v for v in V]+[bits(d) for d in combinations(V,2)]
def reach(g, start, live):
    seen = 0
    todo = 1<<start
    while todo:
        seen |= todo
        new = 0
        for u in indices(todo):
            new |= g[u]
        todo = new & live & ~seen
    return seen

for term in combinations((1,2,3,4,6,7,8,9),2):
    O = tuple(i for i in I if i not in term)
    p = tuple(i if i in term else 10+O.index(i) for i in I)
    tau = [None]*18
    for i in I:
        tau[i],tau[p[i]] = p[i],i
    def rev(mask):
        return bits(tau[z] for z in indices(mask))
    H = {(u,v) for i,j in enumerate(parent) for u,v in ((i,p[j]),(j,p[i]))}
    ht = tuple(bits(v for u,v in H if u==i) for i in I)
    tm = bits(term)
    assert len(H)==18 and tuple(x.bit_count() for x in ht)==deg
    for m in range(1<<6):
        free = [i for i in O if i not in (0,5)]
        qa = tuple(i for i in O if i==0 or (i in free and m>>free.index(i)&1))
        qb = tuple(i for i in O if i not in qa)
        A = bits(qa) | bits(p[i] for i in qb)
        B = full ^ tm ^ A
        assert A.bit_count()==B.bit_count()==8 and rev(A)==B
        key = term,qa
        stages["role orbits"] += 1
        if any((u,v) not in ((0,p[0]),(5,p[5])) and
               ((A>>u & B>>v & 1) or (B>>u & A>>v & 1)) for u,v in H):
            continue
        stages["double-cut heavy compatible"] += 1
        terminal_options = []
        u,w = term
        for j in combinations(O,4-deg[u]):
            for k in combinations(O,4-deg[w]):
                n1,n2 = bits(j),bits(k)
                dest = ht[u] | ht[w] | n1 | n2
                if max((dest&A).bit_count(),(dest&B).bit_count())<=2:
                    terminal_options.append((n1,n2))
        if not terminal_options:
            continue
        stages["terminal-union compatible"] += 1
        for n1,n2 in terminal_options:
            for a in qa:
                for b in qb:
                    # Unique light orbit p[a]->b, p[b]->a.
                    def cols(group):
                        return tuple(3-int(i in (a,b))-(n1>>i&1)-(n2>>i&1) for i in group)
                    ma,mb = matrices(qa,cols(qa)),matrices(qb,cols(qb))
                    if not ma or not mb:
                        continue
                    count = len(ma)*len(mb)
                    forest[key] += count
                    byterm[term] += count
                    for ga in ma:
                        for gb in mb:
                            g = [0]*18
                            for tail,head in H:
                                g[tail] |= 1<<head
                            g[p[a]] |= 1<<b
                            g[p[b]] |= 1<<a
                            N = dict(zip(qa,ga)) | dict(zip(qb,gb)) | {u:n1,w:n2}
                            for i,ns in N.items():
                                g[i] |= ns
                                for j in indices(ns):
                                    g[p[j]] |= 1<<p[i]
                            def depth(root,Y):
                                for i in range(root+1,root+5):
                                    j = i-1
                                    X = rev(full & ~(Y | (1<<j) | N[j]))
                                    head = p[j]
                                    if not (X>>i&1) or X>>head&1:
                                        return i-root-1
                                    boundary = 0
                                    for z in indices(X):
                                        boundary |= g[z] & (~(1<<head) if z==i else full)
                                    boundary &= ~X
                                    if boundary>>head&1 or boundary.bit_count()!=2:
                                        return i-root-1
                                    Y = full ^ (X|boundary)
                                return 4
                            d = depth(0,B),depth(5,A)
                            depths[d] += 1
                            if d!=(4,4):
                                continue
                            graphcounts["joint"] += 1
                            rg = [bits(i for i in V if g[i]>>j&1) for j in V]
                            def strong(g,rg,dm):
                                live = full ^ dm
                                r = (live & -live).bit_length()-1
                                return reach(g,r,live)==live and reach(rg,r,live)==live
                            if not all(strong(g,rg,dm) for dm in all_dels):
                                continue
                            E = [(i,j) for i in V for j in indices(g[i])]
                            cert = {}
                            for i,j in E:
                                g[i] ^= 1<<j
                                rg[j] ^= 1<<i
                                dm = next((dm for dm in all_dels if not strong(g,rg,dm)),None)
                                g[i] ^= 1<<j
                                rg[j] ^= 1<<i
                                if dm is not None:
                                    cert[i,j] = tuple(indices(dm))
                            if len(cert)==len(E):
                                print("COUNTEREXAMPLE:",key,p,E,cert,len(all_dels),flush=True)
                                raise SystemExit
print("role-orbit filters:",dict(stages))
print("degree-feasible orbits after both root cuts and terminal bound:",len(forest))
print("completions by terminal positions:",sorted(byterm.items()))
print("completions by orbit:",sorted(forest.items()))
print("joint consecutive nonfixed cut depths from the two roots:",sorted(depths.items()))
print("full joint completions:",graphcounts["joint"])
assert sum(forest.values())==sum(depths.values())
```
