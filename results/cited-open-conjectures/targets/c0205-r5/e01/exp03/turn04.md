```python
from collections import Counter
from itertools import combinations
from math import gcd
from random import Random
from threading import Timer
from time import monotonic
from pysat.solvers import Minisat22

def bits(x):
    while x:
        b = x & -x
        yield b.bit_length() - 1
        x ^= b

def mask(xs):
    return sum(1 << x for x in xs)

def rectangles(P):
    n = len(P)
    cols = [mask(i for i in range(n) if P[i] >> j & 1) for j in range(n)]
    assert all(x.bit_count() == 6 for x in (*P, *cols))
    rect = set()
    for R in range(1, 1 << n):
        s = R.bit_count()
        t = n-2-s
        if min(s, t) < 2:
            continue
        ii = tuple(bits(R))
        eligible = [1 << j for j in range(n) if (R & cols[j]).bit_count() <= 2]
        for qq in combinations(eligible, t):
            Q = sum(qq)
            F = 0
            for i in ii:
                z = P[i] & Q
                if z.bit_count() > 2:
                    break
                F |= z << (n*i)
            else:
                if not F:
                    return None
                rect.add(F)
    # Every feasible thinning hits every rectangle. If a rectangle has
    # a sole surviving entry, every contained crossing set has that same entry.
    minimal = set()
    for F in sorted(rect, key=int.bit_count):
        sub = (F-1) & F
        while sub and sub not in minimal:
            sub = (sub-1) & F
        if not sub:
            minimal.add(F)
    return tuple(sorted(minimal))

def model(P, rect, orbit):
    n = len(P)
    E = [i*n+j for i in range(n) for j in bits(P[i])]
    sv = Minisat22()
    count = n*n
    def var():
        nonlocal count
        count += 1
        return count
    def clause(c):
        sv.add_clause(list(c))
    m = {e:var() for e in E}
    r = [var() for _ in P]
    c = [var() for _ in P]
    for i in range(n):
        for star, high in (([e for e in E if e//n == i], r[i]),
                           ([e for e in E if e%n == i], c[i])):
            es = [e+1 for e in star]
            for a in combinations(es, 3):
                clause(a)
            for a in combinations(es, 2):
                clause((-high, *a))
            for a in combinations(es, 5):
                clause((high, *(-v for v in a)))
            ms = [m[e] for e in star]
            clause(ms)
            for u, v in combinations(ms, 2):
                clause((-u, -v))
    hh = []
    for e in E:
        i, j = divmod(e, n)
        clause((-m[e], e+1))
        clause((-m[e], r[i], c[j]))
        if orbit is None:
            v = var()
            hh.append(v)
            for lit in (r[i], c[j], m[e]):
                clause((-v, lit))
    if orbit is None:
        clause(hh)
    else:
        # A simultaneous translation puts a high-high matched pair in row 0.
        # Affine stabilizers of the shift set then reduce its column to an orbit rep.
        clause((r[0],))
        clause(m[j] for j in orbit)
        for j in orbit:
            clause((-m[j], c[j]))
    wit = {e:[] for e in E}
    for F in rect:
        edges = tuple(bits(F))
        clause(e+1 for e in edges)
        v = var()
        for a,b in combinations(edges, 2):
            clause((-v, -(a+1), -(b+1)))
        for e in edges:
            wit[e].append(v)
    for e in E:
        i, j = divmod(e, n)
        clause((-(e+1), -r[i], -c[j], m[e], *wit[e]))
    return sv, m

def direct(P, m):
    n = len(P)
    full = (1 << n)-1
    out = [mask(v for v in range(n) if u != v and P[u] >> m[v] & 1)
           for u in range(n)]
    def reach(u, S):
        q = seen = 1 << u
        while q:
            b = q & -q
            q ^= b
            a = out[b.bit_length()-1] & ~(S | seen)
            seen |= a
            q |= a
        return seen
    sets = [mask(t) for z in range(3) for t in combinations(range(n), z)]
    strong = Counter(S.bit_count() for S in sets
                     if all(reach(u, S) == (full ^ S) for u in bits(full ^ S)))
    w, redundant = [], []
    for u in range(n):
        for v in bits(out[u]):
            out[u] ^= 1 << v
            for S in sets:
                if not S & (1 << u | 1 << v) and not reach(u,S) & (1 << v):
                    w.append((u,v,S))
                    break
            else:
                redundant.append((u,v))
            out[u] ^= 1 << v
    deg = [(x.bit_count(), sum(y >> u & 1 for y in out)) for u,x in enumerate(out)]
    return dict(strong), w, redundant, deg

def circulants(n):
    units = [a for a in range(n) if gcd(n,a) == 1]
    todo = set(combinations(range(n), 6))
    cases = []
    while todo:
        T = min(todo)
        transforms = [(tuple(sorted((a*j+b)%n for j in T)),a,b)
                      for a in units for b in range(n)]
        equiv = {x for x,_,_ in transforms}
        todo -= equiv
        stab = [(a,b) for x,a,b in transforms if x == T]
        reps = [j for j in T if j == min((a*j+b)%n for a,b in stab)]
        P = tuple(mask((i+j)%n for j in T) for i in range(n))
        cases.append((T, P, reps, len(equiv)))
    return cases

known = {
    11: ((543,63,1055,287,1055,2016,2016,1520,996,1761,970),
         (527,59,29,30,1047,1824,1632,1488,484,1696,968),
         (2,1,4,3,0,5,9,7,6,10,8),8),
    12: ((318,573,123,183,1071,63,3972,3912,3792,3521,3010,4032),
         (302,29,122,23,1067,53,2948,3392,3728,1473,3008,1856),
         (5,0,3,4,1,2,8,6,11,7,9,10),9)
}

def run(n):
    block, B, m, gap = known[n]
    fs = rectangles(block)
    selected = sum(x << (i*n) for i,x in enumerate(B))
    assert all(F & selected for F in fs)
    ess = 0
    for F in fs:
        z = F & selected
        if z.bit_count() == 1:
            ess |= z
    hh = {(i,j) for i in range(n) for j in bits(B[i])
          if B[i].bit_count() >= 5 and sum(x >> j & 1 for x in B) >= 5}
    non = {(i,v) for i,j in hh if not (ess >> (n*i+j) & 1)
           for v in [m.index(j)] if i != v}
    strong, w, redundant, deg = direct(B,m)
    assert non == set(redundant) and len(non) == gap
    cases = circulants(n)
    print("order", n, "known gap cross-check", gap, "cyclic equivalence classes",
          len(cases), "labeled shift sets", sum(x[3] for x in cases), flush=True)
    stats, weighted = Counter(), Counter()
    unresolved = []
    for T,P,reps,mult in [(None,block,None,1)] + cases:
        rect = fs if T is None else rectangles(P)
        if rect is None:
            status = "nonexpanding-parent"
        else:
            sv, mv = model(P,rect,reps)
            timer = Timer(3.2 if T is not None else 7, sv.interrupt)
            timer.start()
            try:
                ans = sv.solve_limited(expect_interrupt=True)
            finally:
                timer.cancel()
                timer.join()
            if ans is True:
                pos = set(v for v in sv.get_model() if v > 0)
                rows = tuple(mask(j for j in bits(P[i]) if n*i+j+1 in pos)
                             for i in range(n))
                mm = tuple(next(j for j in bits(P[i]) if mv[n*i+j] in pos)
                           for i in range(n))
                strong, w, redundant, deg = direct(rows,mm)
                print("SAT", n, "parent", P, "rows", rows, "matching", mm,
                      "strong by deletion size", strong, "noncritical", redundant,
                      "out,in", deg, "arc witnesses (tail,head,S-mask)", w, flush=True)
                assert strong == {0:1,1:n,2:n*(n-1)//2} and not redundant
                assert (3,3) not in deg and any(min(d)>3 for d in deg)
                sv.delete()
                return True
            status = "UNSAT" if ans is False else "timeout"
            sv.delete()
        if T is None:
            print("all thinnings of best two-block parent", status, flush=True)
        else:
            stats[status] += 1
            weighted[status] += mult
            if status == "timeout":
                unresolved.append(T)
    print("cyclic classes", dict(stats), "shift sets", dict(weighted),
          "unresolved representatives", unresolved, flush=True)
    return False

for n in (11,12):
    if run(n):
        break
```
