```python
from itertools import combinations, combinations_with_replacement, product, islice
from functools import lru_cache
from time import monotonic
from pysat.solvers import Solver

cores = {
    "empty": [42, 64, 164, 146, 137, 0],
    "even": [42, 85, 242, 489, 0],
}
branches = [(1, 2), (0, 2), (1, 3), (0, 3)]

def graph(masks):
    g = [0] * (6 + len(masks))
    for j in range(len(g)):
        mask = masks[j-6] if j >= 6 else sum(
            1 << i for i in range(j) if (j-i) in (1, 5))
        for i in range(j):
            if mask >> i & 1:
                g[i] |= 1 << j
                g[j] |= 1 << i
    return g

def bits(s):
    while s:
        b = s & -s
        yield b.bit_length()-1
        s ^= b

def paths6(g):
    allv = (1 << len(g))-1
    def walk(p, available):
        if len(p) == 6:
            if p[0] < p[-1]:
                yield p
            return
        x = p[-1]
        for y in bits(g[x] & available):
            yield from walk(p+(y,), available & ~g[x] & ~(1 << y))
    for x in range(len(g)):
        yield from walk((x,), allv ^ (1 << x))

def component(g):
    seen = 1
    todo = 1
    while todo:
        b = todo & -todo
        todo ^= b
        add = g[b.bit_length()-1] & ~seen
        todo |= add
        seen |= add
    return seen

def retro(g):
    n = len(g)
    B = [v | (1 << i) for i,v in enumerate(g)]
    full = (1 << n)-1
    C = list(combinations_with_replacement(range(n), 3))
    W = {c: full & ~(B[c[0]] | B[c[1]] | B[c[2]]) for c in C}
    nb = [tuple(bits(v)) for v in B]
    @lru_cache(None)
    def expand(s):
        if not s:
            return 0
        b = s & -s
        return B[b.bit_length()-1] | expand(s ^ b)
    counts = [sum(x.bit_count() for x in W.values())]
    while True:
        U = {c: expand(w) for c,w in W.items()}
        T = {}
        for c,s in W.items():
            if s:
                for d in product(*(nb[i] for i in c)):
                    s &= U[tuple(sorted(d))]
                    if not s:
                        break
            T[c] = s
        if T == W:
            break
        W = T
        counts.append(sum(x.bit_count() for x in W.values()))
    return counts, sum(bool(x) for x in W.values()), len(C)

def followups(g, z, ws):
    B = [v | (1 << i) for i,v in enumerate(g)]
    for h, ((a,b), w) in enumerate(zip(branches,ws)):
        candidates = B[w] & ~B[z]
        for i,j in product(bits(B[a]), bits(B[b])):
            yield h,i,j,candidates & ~(B[i] | B[j])

def describe(g, z, ws):
    follow = list(followups(g,z,ws))
    p = sum(1 for _ in paths6(g))
    assert p == 0
    assert g[5] >> z & 1 and all(z != c and not (g[c] >> z & 1) for c in (1,2,4))
    for (a,b),w in zip(branches,ws):
        assert g[z] >> w & 1 and all(w != c and not (g[c] >> w & 1) for c in (a,b,5))
    print("masks", [g[j] % (1 << j) for j in range(6,len(g))],
          "z", z, "four replies", ws,
          "third-round (answered,legal)", [
              (sum(bool(s) for k,i,j,s in follow if k == h),
               sum(k == h for k,i,j,s in follow)) for h in range(4)],
          "P6", p, "edges", sum(x.bit_count() for x in g)//2,
          "connected", component(g) == (1 << len(g))-1,
          "retro(states, surviving openings, total openings)", retro(g), flush=True)

def synth(pins, n, deep, connected, seconds):
    end = monotonic() + seconds
    base = graph(pins)
    m = len(base)
    S = Solver(name="g4")
    nv = 0
    def var():
        nonlocal nv
        nv += 1
        return nv
    def neg(x):
        return not x if type(x) is bool else -x
    def clause(*xs):
        if not any(x is True for x in xs):
            S.add_clause([x for x in xs if x is not False])
    def choose(domain):
        D = {i:var() for i in domain}
        clause(*D.values())
        for a,b in combinations(D.values(),2):
            clause(-a,-b)
        return D
    E = {(i,j): (bool(base[i] >> j & 1) if j < m else var())
         for j in range(n) for i in range(j)}
    def edge(i,j):
        return False if i == j else E[min(i,j),max(i,j)]
    def closed(i,j):
        return True if i == j else edge(i,j)
    Z = choose(range(min(n,m+1)))
    W = [choose(range(min(n,m+2+h))) for h in range(4)]
    for z,sel in Z.items():
        clause(-sel,edge(5,z))
        for c in (1,2,4):
            clause(-sel,neg(closed(c,z)))
    for (a,b),D in zip(branches,W):
        for w,sel in D.items():
            for c in (a,b,5):
                clause(-sel,neg(closed(c,w)))
            for z,zsel in Z.items():
                clause(-sel,-zsel,edge(z,w))

    # A terminal witness is a vertex, not a fresh vertex per history.
    @lru_cache(None)
    def witnesses(w, cops):
        out = []
        for t in range(n):
            req = [edge(w,t)] + [neg(closed(c,t)) for c in cops]
            if any(x is False for x in req):
                continue
            req = list(dict.fromkeys(x for x in req if x is not True))
            if any(-x in req for x in req):
                continue
            if len(req) <= 1:
                out.append(req[0] if req else True)
            else:
                v = var()
                for x in req:
                    clause(-v,x)
                out.append(v)
        return out
    rounds = 0
    try:
        while monotonic() < end:
            S.conf_budget(3000)
            res = S.solve_limited()
            if res is None:
                continue
            if not res:
                return "UNSAT", rounds, None
            model = set(x for x in S.get_model() if x > 0)
            g = [0]*n
            for (i,j),e in E.items():
                if e is True or (type(e) is int and e in model):
                    g[i] |= 1 << j
                    g[j] |= 1 << i
            z = next(i for i,s in Z.items() if s in model)
            ws = [next(i for i,s in D.items() if s in model) for D in W]
            bad = False
            for p in islice(paths6(g),160):
                clause(*(neg(edge(p[i],p[j])) if j == i+1 else edge(p[i],p[j])
                         for i,j in combinations(range(6),2)))
                bad = True
            if connected:
                A = component(g)
                rest = ((1 << n)-1) ^ A
                if rest:
                    clause(*(edge(i,j) for i in bits(A) for j in bits(rest)))
                    bad = True
            if deep:
                failed = ((h,i,j) for h,i,j,s in followups(g,z,ws) if not s)
                for h,i,j in islice(failed,32):
                    a,b = branches[h]
                    w = ws[h]
                    clause(-Z[z],-W[h][w],neg(closed(a,i)),neg(closed(b,j)),
                           *witnesses(w,tuple(sorted({i,j,z}))))
                    bad = True
            if not bad:
                return "SAT", rounds, (g,z,ws)
            rounds += 1
        return "TIME", rounds, None
    finally:
        S.delete()

for name,pins in cores.items():
    m = len(graph(pins))
    # m+5 is complete for the first two plies: only z and four replies
    # need to be added to the pins. Do not require this induced graph connected.
    for n in range(m,m+6):
        status, rounds, model = synth(pins,n,False,False,4)
        print(name,"four-way",n,status,rounds,flush=True)
        if model:
            describe(*model)
            break

for name,pins in cores.items():
    m = len(graph(pins))
    # Here every legal pair of guard moves in the entire model is tested.
    # An UNSAT at a single order in this stronger search is only order-specific.
    for d,sec in [(2,3),(3,4),(4,5),(5,8),(6,12),(8,16),(10,22),(14,26)]:
        n = m+d
        status, rounds, model = synth(pins,n,True,True,sec)
        print(name,"5->z + both guards",n,status,rounds,flush=True)
        if model:
            describe(*model)
            break
```
