```python
from itertools import combinations, product
from functools import lru_cache
from math import gcd

@lru_cache(None)
def half(d, outdeg, indeg):
    n = 2*d
    choices = []
    for a in range(2):
        orbits = [(a, b, t) for b in range(2) for t in range(d) if a != b or t]
        choices.append(list(combinations(orbits, outdeg[a])))
    graphs = []
    for left, right in product(*choices):
        orbits = left + right
        if tuple(sum(b == j for a,b,t in orbits) for j in range(2)) != indeg:
            continue
        rows = [0]*n
        for a,b,t in orbits:
            for z in range(d):
                rows[a*d+z] |= 1 << (b*d+(z+t)%d)
        graphs.append(tuple(rows))

    # For every local shore pair, a bitset of all internal graphs avoiding A -> B.
    allg = (1 << len(graphs))-1
    avoid = []
    for u in range(n):
        single = [sum(1 << q for q,g in enumerate(graphs) if not (g[u] >> v & 1))
                  for v in range(n)]
        tab = [allg]*(1 << n)
        for b in range(1, 1 << n):
            bit = b & -b
            tab[b] = tab[b ^ bit] & single[bit.bit_length()-1]
        avoid.append(tab)
    cuts = [[], [], []]
    full = (1 << n)-1
    for s in range(1 << n):
        if s.bit_count() > 2:
            continue
        live = full ^ s
        a = live
        while True:
            b = live ^ a
            ok, tmp = allg, a
            while tmp and ok:
                bit = tmp & -tmp
                ok &= avoid[bit.bit_length()-1][b]
                tmp ^= bit
            if ok:
                cuts[s.bit_count()].append((a,b,ok))
            if not a:
                break
            a = (a-1) & live
    return graphs, cuts

@lru_cache(None)
def heavy_types(d):
    # 0 = no fixed heavy crossing, 1..3 = exactly one, -1 = multiple.
    f = (1 << d)-1
    table = []
    for bx in range(1 << (2*d)):
        row = []
        for ay in range(1 << (2*d)):
            x1,x2,y1,y2 = bx & f, bx >> d, ay & f, ay >> d
            hits = (y1 & x1) | ((y1 & x2) << d) | ((y2 & x2) << (2*d))
            row.append(0 if not hits else -1 if hits & (hits-1)
                       else 1+(hits.bit_length()-1)//d)
        table.append(row)
    return table

def enumerate_wiring(d,i,j,t):
    xs,xc = half(d, (3-(i==0),3-(i==1)), (3,2))
    ys,yc = half(d, (2,3), (3-(j==0),3-(j==1)))
    heavy = heavy_types(d)
    light = [sum(1 << (j*d+(z+t)%d) for z in range(d) if a >> (i*d+z) & 1)
             for a in range(1 << (2*d))]
    rectangles = {}
    for sx in range(3):
        for ax,bx,xok in xc[sx]:
            acc = rectangles.setdefault(xok, [0]*4)
            h, l = heavy[bx], light[ax]
            for ay,by,yok in yc[2-sx]:
                c = h[ay]
                if c >= 0 and not (l & by) and (ax or ay) and (bx or by):
                    acc[c] |= yok
    crossed = [[0]*4 for _ in xs]
    for xok,acc in rectangles.items():
        while xok:
            bit = xok & -xok
            row = crossed[bit.bit_length()-1]
            for c in range(4):
                row[c] |= acc[c]
            xok ^= bit
    hist, examples = [0]*8, {}
    ally = (1 << len(ys))-1
    for x,(bad,*critical) in enumerate(crossed):
        for mask in range(8):
            good = ally & ~bad
            for q in range(3):
                good &= critical[q] if mask >> q & 1 else ~critical[q]
            hist[mask] += good.bit_count()
            if good and mask not in examples:
                y = (good & -good).bit_length()-1
                rows = list(xs[x]) + [r << (2*d) for r in ys[y]]
                for z in range(d):
                    rows[i*d+z] |= 1 << ((2+j)*d+(z+t)%d)
                    rows[2*d+z] |= (1 << z) | (1 << (d+z))
                    rows[3*d+z] |= 1 << (d+z)
                examples[mask] = rows
    return len(xs)*len(ys), tuple(hist), examples

def reach(rows, u, live):
    seen = todo = 1 << u
    while todo:
        b = todo & -todo
        new = rows[b.bit_length()-1] & live & ~seen
        todo = (todo ^ b) | new
        seen |= new
    return seen

def audit(d, rows, mask):
    n = 4*d
    full = (1 << n)-1
    rev = [sum(1 << u for u in range(n) if rows[u] >> v & 1) for v in range(n)]
    for v in range(n):
        assert not (rows[v] >> v & 1)
        assert (rows[v].bit_count(),rev[v].bit_count()) == ((3,4) if v < 2*d else (4,3))
    deletions = [(s, full ^ sum(1 << v for v in s))
                 for k in range(3) for s in combinations(range(n), k)]
    for s,live in deletions:
        root = (live & -live).bit_length()-1
        assert reach(rows,root,live) == reach(rev,root,live) == live
    def witness(u,v):
        assert rows[u] >> v & 1
        g = rows.copy()
        g[u] ^= 1 << v
        for s,live in deletions:
            if live >> u & 1 and live >> v & 1:
                a = reach(g,u,live)
                if not (a >> v & 1):
                    return (s,a)
        return None
    reps = [(2*d,0),(2*d,d),(3*d,d)]
    ws = [witness(u,v) for u,v in reps]
    assert sum(1 << q for q,w in enumerate(ws) if w is not None) == mask
    if mask == 7:
        cert = {(u,v): witness(u,v) for u in range(n) for v in range(n) if rows[u] >> v & 1}
        assert all(w is not None for w in cert.values())
        print("COUNTEREXAMPLE d, rows, strong deletion counts, arc:(S,reachable mask):",
              d, rows, [sum(len(s)==k for s,_ in deletions) for k in range(3)], cert, flush=True)
    return ws

for d in (3,4):
    best = -1
    total_deg = 0
    totals = [0]*8
    for i,j in product(range(2),repeat=2):
        by_gcd = {}
        for t in range(d):
            count,hist,examples = enumerate_wiring(d,i,j,t)
            assert hist == by_gcd.setdefault(gcd(d,t), hist)
            print("d,i,j,shift:", (d,i+1,j+1,t), "degree-feasible:", count,
                  "strong by exact mask 0..7:", hist, flush=True)
            total_deg += count
            totals = [a+b for a,b in zip(totals,hist)]
            for mask,rows in examples.items():
                ws = audit(d,rows,mask)
                if mask.bit_count() > best:
                    best = mask.bit_count()
                    best_example = (i+1,j+1,t,mask,rows,ws)
    print("TOTAL d, degree-feasible, mask counts:", d,total_deg,totals)
    print("BEST d, (i,j,shift,mask,rows,rep witnesses (S,reachable mask)):",d,best_example,flush=True)
```
