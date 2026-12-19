```python
from pathlib import Path
import sys, json, time
work = Path.cwd() / "p8-forced-reply-84wkw18r"
sys.path.insert(0,str(work))
import experiment as e

game = r'''
from itertools import combinations, combinations_with_replacement as cwr, product
from functools import lru_cache
import experiment as e

def pair_rules(A):
    # Both fresh vertices x,y lie on a new P8; if adjacent they are consecutive.
    # Record the pattern on the remaining six vertices for each orientation.
    n = len(A)
    for s in combinations(range(n),6):
        U = e.mask(s)
        f = e.forest(A,U)
        if not f or len(f)>2:
            continue
        if len(f)==1:
            for p in e.orientations(f[0]):
                h = 1 << p[-1]
                yield U,h,0,p+(n,n+1)
                yield U,0,h,(n,n+1)+p[::-1]
        else:
            for L,R in (f,f[::-1]):
                for p in e.orientations(L):
                    for q in e.orientations(R):
                        yield U,1 << p[-1],1 << q[0],p+(n,n+1)+q

def abstract(A):
    n = len(A)
    bad = e.type_paths(A)
    types = [t for t,p in enumerate(bad) if p is None]
    ids = {t:n+i for i,t in enumerate(types)}
    nobj = n+len(types)
    full = (1 << nobj)-1
    named = (1 << n)-1
    adj = [a | (1 << i) for i,a in enumerate(A)] + [0]*len(types)
    ban = [0]*nobj
    rules = list(pair_rules(A))
    last = -1
    for U,x,y,p in rules:
        if U!=last:
            last = U
            idx = {}
            rows = {}
        def group(h):
            if h not in rows:
                t = named ^ U
                a = []
                while True:
                    i = ids.get(t|h)
                    if i is not None:
                        a.append(i)
                    if not t:
                        break
                    t = (t-1) & (named ^ U)
                idx[h] = a
                rows[h] = sum(1 << i for i in a)
            return rows[h]
        B = group(y)
        group(x)
        for i in idx[x]:
            ban[i] |= B
    for t,i in ids.items():
        b = 1 << i
        for v in e.bits(t):
            adj[v] |= b
        adj[i] = t | ((full ^ named) & ~ban[i]) | b
    return types,adj,bad,rules

def setup(A):
    n = len(A)
    N = [tuple(e.bits(a | (1 << i))) for i,a in enumerate(A)]
    C = list(cwr(range(n),5))
    # A row index at layer j represents j fixed destinations and 5-j
    # unmoved sources. Intersections over legal moves factor one cop at a time.
    rows = {(D,()):i for i,D in enumerate(C)}
    layers = []
    for j in range(4,-1,-1):
        nextrows = {}
        links = []
        for D in cwr(range(n),j):
            for src in cwr(range(n),5-j):
                nextrows[D,src] = len(links)
                links.append(tuple(rows[tuple(sorted(D+(x,))),src[1:]]
                                   for x in N[src[0]]))
        layers.append(links)
        rows = nextrows
    assert all(rows[(),c]==i for i,c in enumerate(C))
    return N,C,layers

def meet(values,layers):
    # Intern equal bitsets. Most partial intersections are identical;
    # intersection by interned id can exploit this without allocating bitsets.
    for links in layers:
        cache = {}
        nxt = []
        for L in links:
            k = tuple(values[i] for i in L)
            v = cache.get(k)
            if v is None:
                v = k[0]
                for w in k[1:]:
                    v &= w
                cache[k] = v
            nxt.append(v)
        values = nxt
    return values

def solve(A,required,debug=False):
    import time
    tm = time.monotonic()
    n = len(A)
    types,adj,bad,rules = abstract(A)
    ta = time.monotonic()
    N,C,layers = setup(A)
    tb = time.monotonic()
    full = (1 << len(adj))-1
    pos = {c:i for i,c in enumerate(C)}
    safe = []
    for c in C:
        x = full
        for v in c:
            x &= ~adj[v]
        safe.append(x)
    S = safe
    counts = [sum(x.bit_count() for x in S)]
    history = []
    zero = 1 << n
    assert types[0]==0
    def reach(s):
        assert s & zero
        g = adj[n]
        rem = s ^ zero
        while rem and g!=full:
            b = rem & -rem
            g |= adj[b.bit_length()-1]
            rem ^= b
        return g
    while True:
        t = time.monotonic()
        reachmap = {s:reach(s) for s in set(S)}
        R = [reachmap[s] for s in S]
        history.append((S,R))
        q = time.monotonic()
        M = meet(R,layers)
        T = [x & y for x,y in zip(S,M)]
        if debug:
            print("  round",len(history),"reach/meet seconds",
                  round(q-t,3),round(time.monotonic()-q,3), "distinct reach",
                  len(set(R)),flush=True)
        if T==S:
            break
        S = T
        counts.append(sum(x.bit_count() for x in S))
    lost = [(c,r) for c,r in required if not (S[pos[c]] >> r & 1)]
    cert = {}
    if lost:
        # Derive a finite strategy DAG for the first required loss, recording
        # sorted sources, labelled legal destinations and every safe child.
        # P8 witnesses for missing type edges are recoverable from pair_rules.
        def prove(c,r):
            row = pos[c]
            assert safe[row] >> r & 1
            j = next(j for j,(s,R) in enumerate(history) if not (s[row] >> r & 1))-1
            key = ",".join(map(str,c))+";"+str(r)
            if key in cert:
                return
            assert j>=0
            s,R = history[j]
            for move in product(*(N[v] for v in c)):
                D = tuple(sorted(move))
                d = pos[D]
                if not (R[d] >> r & 1):
                    children = list(e.bits(safe[d] & adj[r]))
                    cert[key] = (j+1,move,children)
                    for a in children:
                        assert not (s[d] >> a & 1)
                        prove(D,a)
                    return
            raise AssertionError("no eliminating move")
        prove(*lost[0])
    if debug:
        print("  abstract/setup seconds",round(ta-tm,3),round(tb-ta,3),
              "objects/rules",len(adj),len(rules),flush=True)
    return dict(types=len(types),counts=counts,lost=lost,cert=cert)

def run(m,t,roots,debug=False):
    A = e.extend(e.seed(m),t)
    chosen = roots[str(m)]["chosen"]
    assert t in chosen["types"] and e.findpath(A) is None
    required = e.required + ((tuple(chosen["D"]),12),)
    return solve(A,required,debug)
'''
(work/"game.py").write_text(game)
import game as g
roots=json.loads((work/"roots.json").read_text())
for m in (267,571,1023):
    domain=roots[str(m)]["chosen"]["types"]
    for t in domain[:1]:
        ts=time.monotonic()
        z=g.run(m,t,roots,debug=True)
        print("mask/type",m,t,"feasible",z["types"],"counts",z["counts"],
              "lost",z["lost"],"proof nodes",len(z["cert"]),
              "sec",round(time.monotonic()-ts,2),flush=True)
        (work/f"game-{m}-{t}.json").write_text(json.dumps(z,separators=(",",":")))
```
