```python
from itertools import combinations
from collections import Counter
from time import monotonic
from threading import Timer
import numpy as np
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType
from pysat.solvers import Solver

P, Q = range(6), range(6, 12)
V = range(24)
FULL = (1 << 24) - 1
deletions = [sum(1 << v for v in s) for t in range(4) for s in combinations(V, t)]
alive = np.array([FULL ^ s for s in deletions], dtype=np.uint32)
assert len(alive) == 2325

def table(rows):
    a = np.zeros((3, 256), dtype=np.uint32)
    for i in range(3):
        for j in range(1, 256):
            b = j & -j
            a[i, j] = int(a[i, j-b]) | rows[8*i + b.bit_length()-1]
    return a

def reach(rows, start):
    a = table(rows)
    z = start & alive
    while True:
        t = (z | a[0, z & 255] | a[1, (z >> 8) & 255] | a[2, z >> 16]) & alive
        if np.array_equal(t, z):
            return z
        z = t

def vertices(mask):
    return [v for v in V if mask >> v & 1]

def join(half, perm):
    return (set(half) | {(y+12, x+12) for x,y in half}
            | {(i, i+12) for i in range(4)}
            | {(18+i, 6+perm[i]) for i in range(4)})

def inspect(edges):
    out, inc = [0]*24, [0]*24
    for x,y in edges:
        assert x != y
        out[x] |= 1 << y
        inc[y] |= 1 << x
    assert Counter((a.bit_count(), b.bit_count()) for a,b in zip(out,inc)) == {(5,4):12,(4,5):12}
    root = alive & (~alive + np.uint32(1))
    for rows,rev in ((out,False),(inc,True)):
        r = reach(rows,root)
        bad = np.flatnonzero(r != alive)
        if bad.size:
            i = int(bad[0])
            L, R = int(r[i]), int(alive[i] ^ r[i])
            return (R,L) if rev else (L,R), None
    wit = {}
    for x,y in sorted(edges):
        if out[x].bit_count() == 4:
            s = out[x] ^ (1 << y)
            L = 1 << x
        elif inc[y].bit_count() == 4:
            s = inc[y] ^ (1 << x)
            L = FULL ^ s ^ (1 << y)
        elif (x < 12) != (y < 12):
            other = [u for u,v in edges if (u < 12) == (x < 12) and (u < 12) != (v < 12) and u != x]
            s = sum(1 << u for u in other)
            L = ((4095 if x < 12 else 4095 << 12) & ~s)
        else:
            rows = out.copy()
            rows[x] ^= 1 << y
            r = reach(rows, np.uint32(1 << x))
            ids = np.flatnonzero(((alive & (1 << x)) != 0) & ((alive & (1 << y)) != 0) & ((r & (1 << y)) == 0))
            if not ids.size:
                continue
            i = int(ids[0])
            s, L = deletions[i], int(r[i])
        R = FULL ^ (s | L)
        assert s.bit_count() <= 3 and not (s & L) and (L >> x & 1) and (R >> y & 1)
        assert [(u,v) for u,v in edges if (L >> u & 1) and (R >> v & 1)] == [(x,y)]
        wit[x,y] = (L,s)
    return None,wit

def search(perm, seconds):
    deadline = monotonic() + seconds
    pool = IDPool()
    fresh = pool.id
    clauses = []
    def card(a,k,kind):
        fn = getattr(CardEnc,kind)
        clauses.extend(fn(lits=list(a),bound=k,vpool=pool,encoding=EncType.seqcounter).clauses)
    def one(a):
        clauses.append(list(a))
        clauses.extend([-x,-y] for x,y in combinations(a,2))
    def lex_ge(a,b):
        prefix = None
        for x,y in zip(a,b):
            g = [] if prefix is None else [-prefix]
            clauses.append(g + [x,-y])
            p = fresh()
            clauses.append(g + [-x,-y,p])
            clauses.append(g + [x,y,p])
            prefix = p
    internal = {(x,y):fresh() for x in range(12) for y in range(12) if x != y}
    D = dict(internal)
    D.update({(y+12,x+12):v for (x,y),v in internal.items()})
    fixed = {(i,12+i) for i in range(4)} | {(18+i,6+perm[i]) for i in range(4)}
    for x in range(12):
        card([v for (u,y),v in internal.items() if u==x], (5 if x<6 else 4)-int(x<4), 'equals')
        card([v for (u,y),v in internal.items() if y==x], (4 if x<6 else 5)-int(6<=x<10), 'equals')
    back = [internal[x,y] for x in Q for y in P]
    card(back,4,'equals')
    for x in Q:
        card([internal[x,y] for y in P],1,'atmost')
    for y in P:
        card([internal[x,y] for x in Q],1,'atmost')
    F = [[internal[x,y] for y in Q] for x in P]
    card(sum(F,[]),6,'equals')
    ident = tuple(perm)==tuple(range(4))
    for i in (0,1,2,4):
        lex_ge(F[i],F[i+1])
    for j in ((0,1,2,4) if ident else (4,)):
        lex_ge([r[j] for r in F],[r[j+1] for r in F])
    if not ident:
        # Maximize the row-major word over the cyclic rotations of the four Q ports.
        for shift in range(1,4):
            lex_ge(sum(F,[]),[row[(j+shift)%4 if j<4 else j] for row in F for j in range(6)])
    tails, heads = [], []
    for z in range(6):
        a,b = [fresh() for _ in P],[fresh() for _ in Q]
        one(a); one(b)
        for i in P:
            for j in range(6):
                clauses.append([-a[i],-b[j],F[i][j]])
        if z:
            for i in P:
                for h in range(i):
                    clauses.append([-tails[-1][i],-a[h]])
                for j in range(6):
                    for h in range(j+1):
                        clauses.append([-tails[-1][i],-a[i],-heads[-1][j],-b[h]])
        tails.append(a); heads.append(b)
    flags = []
    for rev in range(1 if ident else 2):
        for z in range(6):
            gate = fresh()
            flags.append(gate)
            l,r,s = [[fresh() for _ in V] for __ in range(3)]
            for v in V:
                one([l[v],r[v],s[v]])
            card(s,3,'atmost')
            a,b = tails[z],heads[z]
            for i in P:
                clauses.append([-gate,-a[i],(r[12+i] if rev else l[i])])
            for j in range(6):
                clauses.append([-gate,-b[j],(l[18+j] if rev else r[6+j])])
            # A strong joined graph always has a surviving first-half-to-first-half
            # excursion through the other half. It cannot use the chosen internal arc.
            clauses.append([-gate]+([l[12+i] for i in P]+[r[12+j] for j in Q] if rev
                                     else [r[i] for i in P]+[l[j] for j in Q]))
            for (u,v),lit in D.items():
                c = [-gate,-lit,-l[u],-r[v]]
                if (not rev and u in P and v in Q) or (rev and 18<=u<24 and 12<=v<18):
                    i,j = (v-12,u-18) if rev else (u,v-6)
                    clauses.append(c+[a[i]])
                    clauses.append(c+[b[j]])
                else:
                    clauses.append(c)
            for u,v in fixed:
                clauses.append([-gate,-l[u],-r[v]])
    threshold = {}
    for t in range(1,len(flags)+1):
        g = fresh()
        threshold[t] = g
        cs = CardEnc.atleast(lits=flags,bound=t,vpool=pool,encoding=EncType.seqcounter).clauses
        clauses.extend([[-g]+c for c in cs])
    print("wiring",perm,"variables",pool.top,"clauses",len(clauses),flush=True)
    best, cuts, hist, t = -1, 0, Counter(), 0
    with Solver(name='g4',bootstrap_with=clauses) as sol:
        while monotonic()<deadline:
            tm = Timer(max(0.01,deadline-monotonic()),sol.interrupt)
            tm.daemon = True
            tm.start()
            try:
                ans = sol.solve_limited(assumptions=[threshold[t]] if t else [],expect_interrupt=True)
            finally:
                tm.cancel()
                tm.join()
                sol.clear_interrupt()
            if ans is None:
                break
            if not ans:
                print("UNSAT at selected-witness threshold",t,"physical score multiplier",2 if ident else 1,flush=True)
                break
            model = set(sol.get_model())
            half = sorted(e for e,v in internal.items() if v in model)
            edges = join(half,perm)
            cut,wit = inspect(edges)
            if cut is not None:
                L,R = cut
                assert not any((L>>u & 1) and (R>>v & 1) for u,v in fixed)
                sol.add_clause(list({lit for (u,v),lit in D.items() if (L>>u & 1) and (R>>v & 1)}))
                cuts += 1
                continue
            critical = sorted((x,y) for x,y in wit if (x in P and y in Q) or (18<=x<24 and 12<=y<18))
            score = len(critical)
            assert score >= t*(2 if ident else 1) and len(wit)==96+score
            hist[score] += 1
            if score>best:
                best = score
                print("best",score,"/12; half out-neighbor masks", [sum(1<<y for u,y in half if u==x) for x in range(12)],
                      "critical",critical,flush=True)
            if score==12:
                print("ALL PARTITIONS (arc,L,S; R=complement)",sorted(wit.items()),flush=True)
                break
            t = score//(2 if ident else 1)+1
    print("finish",perm,"best",best,"joined-connectivity cuts",cuts,"verified scores",dict(hist),"last threshold",t,flush=True)

for perm in ((0,1,2,3),(1,2,3,0)):
    search(perm,126)
```
