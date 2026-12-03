```python
from itertools import combinations, product
from collections import Counter
from math import comb

# Recheck cover number two, now including s=3. Every nonisolated
# shape is described by two cover vertices, their private leaves,
# their shared leaves, and the optional edge between them.
def cover_two():
    shapes, feasible = Counter(), Counter()
    for a,b,t,e in product(range(7),range(7),range(7),range(2)):
        c = 2+a+b+t
        if a<b or c<5:
            continue
        E = ([(0,1)] if e else []) + [(0,i) for i in range(2,2+a)]
        E += [(1,i) for i in range(2+a,2+a+b)]
        E += [(j,i) for j in (0,1) for i in range(2+a+b,c)]
        nb = [0]*c
        for i,j in E:
            nb[i] |= 1<<j
            nb[j] |= 1<<i
        R = nb[0].bit_count()
        if not all(nb) or not 2<=R<=6 or max(x.bit_count() for x in nb)!=R:
            continue
        if any(all(i in edge for edge in E) for i in range(c)):
            continue
        pair = [2**i+2**j for i,j in combinations(range(c),2)
                if all(i in edge or j in edge for edge in E)]
        # For R>=3 this is forced by degree. For R=2 this checks
        # the assertion separately on *all* generated shapes.
        assert all(w&1 for w in pair), (a,b,t,e,pair)
        shapes[c-2,R] += 1
        masks = sorted({0,*pair,*[1<<i for i in range(c)
                                    if any(w>>i&1 for w in pair)]})
        S = (1<<c)-1
        def alpha(U):
            surviving = [(1<<i)|(1<<j) for i,j in E if U>>i&1 and U>>j&1]
            if not surviving:
                return U.bit_count()
            common = S
            for z in surviving:
                common &= z
            return U.bit_count()-(1 if common else 2)
        s,B = c-2,2*len(E)-4
        # Missing column-row pair: no x is available.
        need = [{i:s-alpha(S&~(M|nb[i])) for i in range(c) if M>>i&1}
                for M in masks]
        lo = [max([M.bit_count(),*r.values()]) for M,r in zip(masks,need)]
        cost = [v+2-2*M.bit_count() for M,v in zip(masks,lo)]
        # Missing column-column pair: x is available only in a
        # witness with no Y vertex; demand >=2 rules that out.
        req = []
        for i,j in E:
            r = s-alpha(S&~(nb[i]|nb[j]|(1<<i)|(1<<j)))
            if r>=2:
                req.append((2**i+2**j,r))
        P = [j for j,M in enumerate(masks) if M&1]
        Q = [j for j,M in enumerate(masks) if not M&1]
        assert all(masks[j].bit_count()<=1 and cost[j]>=1 for j in Q)
        # Each P row needs R-1 incidences into Q. When R>=3
        # a J-edge at 0 also requires an (R-1)-clique within Q.
        pcap = B//(R-1)-(R-2)
        if pcap<0:
            continue
        def vectors(ids,cap,budget):
            if not ids:
                yield ()
                return
            j = ids[0]
            for z in range(1+min(cap,budget//cost[j] if cost[j] else cap)):
                for tail in vectors(ids[1:],cap-z,budget-z*cost[j]):
                    yield (z,)+tail
        for p in vectors(P,pcap,B):
            rem = B-sum(z*cost[j] for z,j in zip(p,P))
            for q in vectors(Q,rem,rem):
                v = dict(zip(P+Q,p+q))
                y = sum(v.values())
                avail = lambda u: sum(v[j] for j,M in enumerate(masks) if not M&u)
                if any(avail(1<<i)<nb[i].bit_count() for i in range(c)):
                    continue
                if any(v[j] and (lo[j]>=y or any(avail(1<<i)<r for i,r in need[j].items()))
                       for j in v):
                    continue
                if any(avail(u)<r for u,r in req):
                    continue
                for i in range(c):
                    free = [j for j,M in enumerate(masks) if v[j] and not M>>i&1]
                    if any(masks[j].bit_count()==2 for j in free):
                        continue
                    r = max([0,*[r for u,r in req if u>>i&1]])
                    charge = sum(v[j]*need[j].get(i,0) for j in v) + r*max(0,r-1)
                    charge += sum(v[j]*(2-2*masks[j].bit_count()) for j in free)
                    charge += sum(v[j]*cost[j] for j in v if j not in free)
                    if charge>B:
                        break
                else:
                    feasible[s,(a,b,t,e),y] += 1
    print("cover-two shapes by R (distinguished cover, private leaf counts sorted):",
          sorted(Counter({R:sum(z for (s,r),z in shapes.items() if r==R)
                          for _,R in shapes}).items()))
    print("cover-two surviving multiplicity profiles:", sorted(feasible.items()))

# Two-edge star: budget zero fixes G[Y] as cycles and all masks as
# full. Distinct masks force distance <=2, hence a single cycle.
# On any cycle of length >=7 the distance->2 pairs connect it, so
# all masks would coincide. Each isolated column needs a mask, and
# at least two rows must be unmasked at the degree-two hub.
def star_two():
    counts = Counter()
    found = []
    for y in range(3,7):
        for c in range(5,y+2):
            s,n = c-2,c+y+1
            base = [0]*n
            def add(g,i,j):
                g[i] |= 1<<j
                g[j] |= 1<<i
            x = c
            for i,j in combinations(range(c+1),2):
                if (i,j) not in ((0,1),(0,2)):
                    add(base,i,j)
            for i in range(y):
                add(base,c+1+i,c+1+(i+1)%y)
            alphabet = [6]+[1+(1<<j) for j in range(1,c)]
            for ms in product(alphabet,repeat=y):
                if ms.count(6)<2 or any(1+(1<<i) not in ms for i in range(3,c)):
                    continue
                counts[s,y,"profiles"] += 1
                g = base.copy()
                for j,M in enumerate(ms):
                    for i in range(c):
                        if not M>>i&1:
                            add(g,i,c+1+j)
                deg = [u.bit_count() for u in g]
                if min(deg)!=s+2 or max(deg)==n-1:
                    continue
                counts[s,y,"degree_ok"] += 1
                cliques = []
                for T in combinations(range(n),s):
                    H = sum(1<<i for i in T)
                    if all((g[i]|1<<i)&H==H for i in T):
                        cliques.append(H)
                missing = [(i,j) for i,j in combinations(range(n),2) if not g[i]>>j&1]
                if not all(any((g[i]&g[j]&H)==H for H in cliques) for i,j in missing):
                    continue
                counts[s,y,"clique_ok"] += 1
                assert len(missing)==comb(n-s-1,2)+1
                found.append((s,y,ms))
    print("two-edge star, labelled cyclic rows and labelled columns:",sorted(counts.items()))
    print("exact clique-screen survivors:",len(found),found[:8])

cover_two()
star_two()
```
