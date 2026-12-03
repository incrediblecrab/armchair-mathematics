```python
from itertools import combinations, product, islice
from pysat.solvers import Minisat22

def edge(u, v):
    return min(u, v), max(u, v)

def seed(labels, mask):
    p, e = labels[:7], labels[7:]
    on = {edge(u, v) for u, v in zip(p, p[1:])}
    on.update(edge(p[i], e[i]) for i in range(5))
    on.update(edge(p[-1], v) for v in e)
    on.update(edge(u, v) for i, (u, v) in enumerate(combinations(e, 2)) if mask >> i & 1)
    return {edge(u, v): edge(u, v) in on for u, v in combinations(labels, 2)}

def adjacency(n, edges):
    a = [0]*n
    for u, v in edges:
        a[u] |= 1 << v
        a[v] |= 1 << u
    return a

def vertices(s):
    while s:
        b = s & -s
        yield b.bit_length()-1
        s ^= b

def paths8(a):
    def grow(p, room):
        v = p[-1]
        cand = a[v] & room
        if len(p) == 7:
            for w in vertices(cand):
                if w > p[0]:
                    yield p + (w,)
        else:
            room &= ~(a[v] | (1 << v))
            for w in vertices(cand):
                yield from grow(p + (w,), room)
    for v in range(len(a)):
        yield from grow((v,), ((1 << len(a))-1) ^ (1 << v))

def subset_count(a, k):
    count = 0
    for vs in combinations(range(len(a)), k):
        s = sum(1 << v for v in vs)
        deg = [(a[v] & s).bit_count() for v in vs]
        if deg.count(1) != 2 or deg.count(2) != k-2:
            continue
        seen = front = 1 << vs[0]
        while front:
            b = front & -front
            new = a[b.bit_length()-1] & s & ~seen
            front = (front ^ b) | new
            seen |= new
        count += seen == s
    return count

def loop(m, reuse):
    old = seed(tuple(range(12)), m)
    exits = (0,12,13,14,15) if reuse else (12,13,14,15,16)
    new = seed(tuple(range(1,8))+exits, m)
    assert all(old[p] == new[p] for p in old.keys() & new.keys())
    fixed = old | new
    n = max(exits)+1
    base = [p for p,v in fixed.items() if v]
    cross = [p for p in combinations(range(n),2) if p not in fixed]
    var = {p:i for i,p in enumerate(cross,1)}
    with Minisat22() as sat:
        q = len(cross)
        sat.add_clause([q,-q])
        while sat.solve():
            pos = {v for v in sat.get_model() if v > 0}
            extra = [p for p in cross if var[p] in pos]
            a = adjacency(n, base+extra)
            paths = list(islice(paths8(a),64))
            if not paths:
                assert subset_count(a,8) == 0
                return a, extra
            for path in paths:
                clause = []
                for i,j in combinations(range(8),2):
                    v = var.get(edge(path[i],path[j]))
                    if v is not None:
                        clause.append(-v if j == i+1 else v)
                sat.add_clause(clause)
    return None

K = (0,1,2,3,4)
states = [(K,6)]+[(tuple(sorted((set(K)-{i})|{5})),7+i) for i in K]
for m in (5,513,514,576):
    old = seed(tuple(range(12)),m)
    a = adjacency(12,[p for p,v in old.items() if v])
    cl = [x | 1 << v for v,x in enumerate(a)]
    valid = []
    for t in range(4096):
        ext = [x | (((t >> v) & 1) << 12) for v,x in enumerate(a)] + [t]
        if next(paths8(ext),None) is None:
            valid.append(t)
    best = []
    for C,r in states:
        tight = None
        examined = set()
        for move in product(*(vertices(cl[c]) for c in C)):
            d = sum(1 << v for v in set(move))
            if d in examined:
                continue
            examined.add(d)
            cover = 0
            for v in set(move):
                cover |= cl[v]
            if cl[r] & ~cover:
                continue
            options = tuple(t for t in valid if t >> r & 1 and not (t & d))
            key = len(options), tuple(sorted(move)), move, options
            if tight is None or key < tight:
                tight = key
        assert tight is None or tight[0] > 0
        best.append(tight)
    print("mask",m,"admissible types",len(valid),"tightest fresh-type counts by required state",
          [None if t is None else t[0] for t in best], flush=True)
    if m == 5:
        _, st, t = min((t[0],i,t) for i,t in enumerate(best) if t is not None)
        print("anchor priority: (C,r)",states[st],"destinations in cop order",t[2],
              "possible fresh neighborhood masks",t[3], flush=True)
        for reuse in (True,False):
            ans = loop(m,reuse)
            print("mask-5 self-loop reuse",reuse,"exists",ans is not None,flush=True)
            if ans is not None:
                g,extra = ans
                closed = [x | 1 << i for i,x in enumerate(g)]
                def dominates(vs):
                    s = 0
                    for v in vs:
                        s |= closed[v]
                    return s == (1 << len(g))-1
                dom = next(vs for d in range(1,len(g)+1)
                           for vs in combinations(range(len(g)),d) if dominates(vs))
                print("  crosses",extra,"edges",sum(x.bit_count() for x in g)//2,
                      "P7/P8 by subsets",(subset_count(g,7),subset_count(g,8)),
                      "minimum dominating set",dom,flush=True)
```
