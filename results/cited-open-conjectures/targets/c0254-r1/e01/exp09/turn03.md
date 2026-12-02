```python
from itertools import product, combinations
from functools import lru_cache
from collections import Counter, defaultdict

# Exhaust connected instances with exactly two bridges. A bridge cannot be
# a row edge. Its cut splits off an odd number of odd rows, hence 1 versus
# 3. The two isolated leaf rows attach either one per core row, or both to
# one core row. The cores have k >= 2 edges between them (else a third
# bridge). All internal mates have step 2. A single leaf port determines
# the whole leaf matching; rotating that leaf makes its bridge span zero.
def run(n):
    C = range(n)
    words = [x for x in product(range(2), repeat=n)
             if all(not (x[i-1] == x[i] == x[(i+1)%n]) for i in C)]
    W = len(words)
    ALL = (1 << W**2)-1
    block = (1 << W)-1
    repeat = ALL // block
    used = [tuple(x[i] in (x[i-1], x[(i+1)%n]) for i in C) for x in words]
    def lift(indices, side):
        if side == 0:
            return sum(block << (i*W) for i in indices)
        return sum(1 << i for i in indices)*repeat
    def legal(i,j):
        return (i-j)%n in (0,1,2,n-2,n-1)
    col = [[lift([t for t,x in enumerate(words) if x[i]], s) for i in C] for s in (0,1)]
    busy = [[lift([t for t,u in enumerate(used) if u[i]], s) for i in C] for s in (0,1)]
    good = {(i,j): (col[0][i]^col[1][j]) | (ALL ^ (busy[0][i]|busy[1][j]))
            for i in C for j in C if legal(i,j)}

    # Enumerate matchings of the row's chord cycle in step-2 order.
    tilings = []
    def tile(free, inner):
        if not free:
            tilings.append(tuple(sorted(inner)))
            return
        i = min(free)
        rest = free-{i}
        tile(rest, inner)
        for j in ((i-2)%n,(i+2)%n):
            if j in rest:
                tile(rest-{j}, inner+[(i,j)])
    tile(set(C), [])
    assert len(set(tilings)) == len(tilings)
    def rowok(t, inner):
        x,u = words[t],used[t]
        return all(x[i] != x[j] or not (u[i] or u[j]) for i,j in inner)
    leaf, = [e for e in tilings if set(C)-{i for ij in e for i in ij} == {0}]
    L = {(v,u): {2*sum(x)-n for t,x in enumerate(words)
                 if rowok(t,leaf) and (x[0] != v or not (u or used[t][0]))}
         for v in (0,1) for u in (False,True)}
    group = [tuple((a+s*i)%n for i in C) for a in C for s in (-1,1)]
    def profiles(h,side):
        seen = set()
        ans = defaultdict(list)
        for e in tilings:
            free = set(C)-{i for ij in e for i in ij}
            k = len(free)-h
            if k < 2:
                continue
            for P in combinations(sorted(free),h):
                obj = (e,P)
                if side == 0:
                    if obj in seen: continue
                    orbit = {(tuple(sorted(tuple(sorted((g[i],g[j]))) for i,j in e)),
                              tuple(sorted(g[i] for i in P))) for g in group}
                    seen.update(orbit)
                    mass = len(orbit)
                else:
                    mass = 1
                bins = defaultdict(list)
                for t,x in enumerate(words):
                    if not rowok(t,e): continue
                    ds = {2*sum(x)-n}
                    for i in P:
                        ds = {a+b for a in ds for b in L[x[i],used[t][i]]}
                    for d in ds: bins[d].append(t)
                bins = {d:lift(ts,side) for d,ts in bins.items()}
                ans[k].append((tuple(sorted(free-set(P))), bins, mass, obj))
        return ans

    for ha,hb in ((1,1),(2,0)):
        A,B = profiles(ha,0),profiles(hb,1)
        supports = Counter()
        hardest = {}
        reps = 0
        for k in sorted(A.keys() & B.keys()):
            for U,la,mass,objA in A[k]:
                for V,lb,_,objB in B[k]:
                    allowed = [sum(1<<j for j in V if legal(i,j)) for i in U]
                    order = sorted(range(k),key=lambda p: allowed[p].bit_count())
                    I = tuple(U[p] for p in order)
                    adj = tuple(allowed[p] for p in order)
                    start = sum(1<<j for j in V)
                    @lru_cache(None)
                    def per(J):
                        if not J: return 1
                        av = adj[k-J.bit_count()] & J
                        s = 0
                        while av:
                            b = av & -av
                            av ^= b
                            s += per(J^b)
                        return s
                    number = per(start)
                    if number == 0: continue
                    reps += number
                    bins = defaultdict(int)
                    for d1,l in la.items():
                        for d2,r in lb.items():
                            bins[d1+d2] |= l & r
                    def support(g):
                        return tuple(d for d in sorted(bins) if bins[d] & g)
                    # Lower table: assignments surviving every possible
                    # remaining edge. Upper table: assignments surviving
                    # only fixed edges. Equal supports certify all completions.
                    current = []
                    def visit(J,g):
                        p = k - J.bit_count()
                        hi = support(g)
                        lo = g
                        if J:
                            for q in range(p,k):
                                av = adj[q] & J
                                while av:
                                    b = av & -av
                                    av ^= b
                                    lo &= good[I[q],b.bit_length()-1]
                                    if not lo: break
                                if not lo: break
                        if not J or support(lo) == hi:
                            supports[hi] += mass*per(J)
                            opt = min(map(abs,hi), default=10**9)
                            if opt not in hardest:
                                # Materialize a completion even if the subtree
                                # was certified without visiting its leaves.
                                done = list(current)
                                jset = J
                                for q in range(p,k):
                                    j = next(j for j in V if (1<<j)&adj[q]&jset
                                             and per(jset^(1<<j)))
                                    done.append((I[q],j))
                                    jset ^= 1<<j
                                hardest[opt] = (objA,objB,tuple(done),hi)
                            return
                        av = adj[p] & J
                        while av:
                            b = av & -av
                            av ^= b
                            if not per(J^b): continue
                            j = b.bit_length()-1
                            current.append((I[p],j))
                            visit(J^b, g & good[I[p],j])
                            current.pop()
                    visit(start,ALL)
                    per.cache_clear()
        assert all(s == tuple(-d for d in reversed(s)) for s in supports)
        print("n",n,"leaf distribution",(ha,hb),"normalized labeled cores",sum(supports.values()),
              "after first-row symmetry",reps,"exact supports",dict(sorted(supports.items())),
              flush=True)
        for opt in sorted(hardest):
            if opt:
                print("nonzero optimum",opt,"(inner chords,leaf ports) of each core;"
                      " core links; signed support:",hardest[opt],flush=True)

for n in (5,7,9):
    run(n)
```
