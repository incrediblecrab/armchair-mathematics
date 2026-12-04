```python
from itertools import combinations
from functools import lru_cache
from collections import Counter, defaultdict
from threading import Timer
from time import monotonic
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType
from pysat.solvers import Glucose4

N = 40
V = tuple(range(N))
pairs = tuple(combinations(V, 2))
alt = (0, 9, 1, 8, 2, 7, 3, 6, 4, 5)

def certificate(rows):
    # Count by the two actual outer vertices, independently of the SAT variables.
    def blue(i, j):
        return (rows[i] >> j) & 1

    @lru_cache(None)
    def red(i, j, t, reflected):
        if j - i + 1 < t or blue(i, j):
            return 0
        if t == 2:
            return 1
        if reflected:
            return sum(red(i, k, t-1, False) for k in range(i+1, j))
        return sum(red(k, j, t-1, True) for k in range(i+1, j))

    ir = tuple(sum(red(i, j, 10, r) for i, j in pairs) for r in (False, True))
    cycles = sum(blue(i,j) & blue(j,k) & blue(k,l) & blue(l,m) & blue(i,m)
                 for i,j,k,l,m in combinations(V, 5))
    return ir + (cycles,)

def instance(u, v, nx, ny):
    p = IDPool()
    f = []
    E = {(i,j): p.id(('e',i,j)) for i,j in pairs}

    def e(i,j):
        return E[min(i,j), max(i,j)]

    def bound(xs, k, lower=False):
        xs = list(xs)
        if (lower and k <= 0) or (not lower and k >= len(xs)):
            return
        if (lower and k > len(xs)) or (not lower and k < 0):
            f.append([])
        elif lower and k == len(xs):
            f.extend([x] for x in xs)
        elif not lower and k == 0:
            f.extend([-x] for x in xs)
        else:
            fn = CardEnc.atleast if lower else CardEnc.atmost
            f.extend(fn(xs, bound=k, vpool=p, encoding=EncType.seqcounter).clauses)

    X = list(range(u+1, v))
    Y = list(range(v+1, N)) + list(range(u))
    W = X + Y
    c = nx + ny
    f.append([e(u,v)])
    common, outside = {}, {}
    for z in W:
        a, b = e(u,z), e(v,z)
        h, o = p.id(('common',z)), p.id(('outside',z))
        common[z], outside[z] = h, o
        f.extend(([-h,a], [-h,b], [h,-a,-b], [-o,-a], [-o,-b], [o,a,b]))
    bound(outside.values(), c-10)
    for arc, size in ((X,nx), (Y,ny)):
        h = [common[z] for z in arc]
        bound(h,size)
        bound(h,size,True)

    ranks = {}
    for anchor in (u,v):
        order = list(range(anchor+1,N)) + list(range(anchor))
        rank = {z: [p.id(('rank',anchor,z,k)) for k in range(3)] for z in order}
        ranks[anchor] = rank
        bound([e(anchor,z) for z in order],25,True)
        for k in range(3):
            col = [rank[z][k] for z in order]
            bound(col,7,True)
            bound(col,9)
        for j,z in enumerate(order):
            rz = rank[z]
            f.append([-e(anchor,z)] + rz)
            f.extend([-r,e(anchor,z)] for r in rz)
            f.extend([-a,-b] for a,b in combinations(rz,2))
            support = [[], []]
            for w in order[:j]:
                edge, rw = e(w,z), rank[w]
                for h in range(3):
                    for k in range(h+1):
                        f.append([-edge,-rw[h],-rz[k]])
                for h in range(2):
                    s = p.id(('pred',anchor,w,z,h))
                    f.extend(([-s,edge], [-s,rw[h]]))
                    support[h].append(s)
            for k in (1,2):
                f.append([-rz[k]] + support[k-1])

    if nx and ny:
        for arc, ku, kv in ((X,0,2), (Y,2,0)):
            for z in arc:
                f.extend(([-common[z], ranks[u][z][ku]],
                          [-common[z], ranks[v][z][kv]]))
        small, large = (X,Y) if len(X) <= len(Y) else (Y,X)
        candidate = [(z,w) for z in small for w in large]
    else:
        arc = X if nx else Y
        a,b = (u,v) if nx else (v,u)
        for z in arc:
            f.extend(([-common[z], -ranks[a][z][2]],
                      [-common[z], -ranks[b][z][0]]))
        candidate = list(combinations(arc,2))

    incident = defaultdict(list)
    outgoing = defaultdict(list)
    for z,w in candidate:
        m = p.id(('match',z,w))
        f.extend(([-m,common[z]], [-m,common[w]], [-m,e(z,w)]))
        if not (nx and ny):
            f.extend([-m,lit] for lit in
                     (ranks[a][z][0], ranks[b][z][1],
                      ranks[a][w][1], ranks[b][w][2]))
        incident[z].append(m)
        incident[w].append(m)
        outgoing[z].append(m)
    for ms in incident.values():
        bound(ms,1)
    hits = []
    for z,ms in outgoing.items():
        h = p.id(('outgoing',z))
        f.append([-h] + ms)
        hits.append(h)
    bound(hits,c-9,True)

    # A full nine-common side in a two-arc branch is a known red K9.
    # Specialize both exact path clauses on K9 plus each external vertex.
    if nx and ny:
        for arc,size in ((X,nx),(Y,ny)):
            if len(arc) == size == 9:
                clique = set(arc)
                for i,j in combinations(arc,2):
                    f.append([-e(i,j)])
                for z in set(V)-clique:
                    t = sorted(clique | {z})
                    for perm in (alt, tuple(9-k for k in alt)):
                        path = [t[k] for k in perm]
                        f.append([e(i,j) for i,j in zip(path,path[1:]) if z in (i,j)])

    for z in V:
        bound([e(z,w) for w in V if w != z],27)

    # L_t(i,j): a red path starting at i with all vertices in [i,j].
    # R_t(i,j) starts at j. The original linear cut never changes.
    prev = None
    for t in range(2,11):
        cur = {}
        for gap in range(t-1,N):
            for i in range(N-gap):
                j = i+gap
                for r in (0,1):
                    edge = e(i,j)
                    clause = [edge]
                    if t > 2:
                        inner = (i,j-1,0) if r else (i+1,j,1)
                        clause.append(-prev[inner])
                    if t < 10:
                        h = p.id(('red',t,i,j,r))
                        cur[i,j,r] = h
                        clause.append(h)
                        if gap >= t:
                            sub = (i+1,j,r) if r else (i,j-1,r)
                            f.append([-cur[sub],h])
                    f.append(clause)
        prev = cur

    # A blue four-edge increasing path cannot have a blue closing edge.
    prev = E
    for length in (2,3,4):
        cur = {}
        for i,j in pairs:
            if j-i < length:
                continue
            end = -e(i,j) if length == 4 else p.id(('blue',length,i,j))
            cur[i,j] = end
            for k in range(i+length-1,j):
                f.append([-prev[i,k],-e(k,j),end])
        prev = cur
    return f,E

def run(case, seconds):
    f,E = instance(*case)
    with Glucose4(bootstrap_with=f) as s:
        timer = Timer(seconds,s.interrupt)
        timer.daemon = True
        timer.start()
        try:
            ans = s.solve_limited(expect_interrupt=True)
        finally:
            timer.cancel()
            timer.join()
        if ans is True:
            model = set(s.get_model())
            rows = [0]*N
            for (i,j),lit in E.items():
                if lit in model:
                    rows[i] |= 1 << j
                    rows[j] |= 1 << i
            counts = certificate(rows)
            print("FULL COLORING",case,"blue rows, bit j = neighbor j:",
                  [hex(x) for x in rows],"(I,R,C)",counts,flush=True)
            assert counts == (0,0,0)
        return 'SAT' if ans is True else 'UNSAT' if ans is False else 'UNKNOWN'

# Start with tight placements, in both orientations relative to the fixed cut.
# The nonsaturated side of each two-arc case has entirely free common locations.
groups = defaultdict(list)
for c in range(12,16):
    for u in range(1,15):
        groups['two/full-X9',c].append((u,u+10,9,c-9))
    for u in range(1,5):
        groups['two/full-Y9',c].append((u,u+30,c-9,9))
    for u in (1,4,8):
        groups['one/full-X',c].append((u,u+c+1,c,0))
    for u in (1,3,5):
        groups['one/full-Y',c].append((u,u+39-c,0,c))

start = monotonic()
stats = defaultdict(Counter)
excluded = defaultdict(list)
stop = False
for roundno in range(max(map(len,groups.values()))):
    for key,cases in groups.items():
        if roundno >= len(cases):
            continue
        if monotonic()-start > 260:
            stop = True
            break
        case = cases[roundno]
        status = run(case, 1.6)
        stats[key][status] += 1
        if status == 'UNSAT':
            excluded[key].append(case[0])
        if status == 'SAT':
            stop = True
            break
    if stop:
        break
    if roundno in (0,3,7):
        print("completed rounds",roundno+1,"seconds",round(monotonic()-start,1),
              "totals",sum(stats.values(),Counter()),flush=True)
for key in groups:
    print(key,"of",len(groups[key]),dict(stats[key]),"UNSAT u =",excluded[key])
```
