```python
from collections import Counter
from functools import lru_cache
from itertools import combinations, product, accumulate
from time import monotonic
from pysat.solvers import Solver

def compositions(n, t):
    if t == 1:
        yield (n,)
    else:
        for i in range(n + 1):
            for rest in compositions(n - i, t - 1):
                yield (i,) + rest

@lru_cache(None)
def path_clauses(k, widths, pairs):
    off = {}
    top = 0
    for g, h in pairs:
        off[g, h] = top
        top += widths[g] * widths[h]
    a = k + 1
    order = tuple(i//2 if i%2 == 0 else a-1-i//2 for i in range(a))
    masks = set()
    for occ in compositions(a, len(widths)):
        if any(c > w for c, w in zip(occ, widths)):
            continue
        groups = [g for g, c in enumerate(occ) for _ in range(c)]
        ranges = [tuple(combinations(range(w), c)) for w, c in zip(widths, occ)]
        for o in (order, tuple(k-i for i in order)):
            edges = []
            for p, q in zip(o, o[1:]):
                i, j = sorted((p, q))
                g, h = groups[i], groups[j]
                if g == h:
                    continue
                if (g, h) not in off:
                    break
                edges.append((off[g,h], widths[h], i, j))
            else:
                for choice in product(*ranges):
                    local = sum(choice, ())
                    masks.add(sum(1 << (d + local[i]*w + local[j])
                                  for d, w, i, j in edges))
    minimal = set()
    for m in sorted(masks, key=int.bit_count):
        sub = (m-1) & m
        while sub and sub not in minimal:
            sub = (sub-1) & m
        if sub not in minimal:
            minimal.add(m)
    return tuple(tuple(i for i in range(m.bit_length()) if (m >> i) & 1)
                 for m in minimal)

def recount(k, widths, masks):
    b = len(widths)
    n = sum(widths)
    assert n == k*(2*b-1)//2
    offsets = (0,) + tuple(accumulate(widths))
    layer = [g for g,w in enumerate(widths) for _ in range(w)]
    def step(g,i,j):
        return (masks[g] >> (i*widths[g+1]+j)) & 1
    reach = [{i} for i in range(widths[0])]
    for g in range(b-1):
        reach = [{j for i in row for j in range(widths[g+1]) if step(g,i,j)}
                 for row in reach]
    B = [[0]*n for _ in range(n)]
    for i,j in combinations(range(n),2):
        g,h = layer[i],layer[j]
        p,q = i-offsets[g],j-offsets[h]
        if h == g+1:
            B[i][j] = step(g,p,q)
        elif (g,h) == (0,b-1):
            B[i][j] = int(q not in reach[p])
        else:
            B[i][j] = int(g != h)
    # Counts by outermost vertices; deleting the first vertex reverses orientation.
    L = [[int(i<j and not B[i][j]) for j in range(n)] for i in range(n)]
    R = [r[:] for r in L]
    for _ in range(3,k+2):
        L,R = ([[sum(R[h][j] for h in range(i+1,j)) if i<j and not B[i][j]
                 else 0 for j in range(n)] for i in range(n)],
               [[sum(L[i][h] for h in range(i+1,j)) if i<j and not B[i][j]
                 else 0 for j in range(n)] for i in range(n)])
    P = B
    for _ in range(2,b):
        P = [[sum(P[i][h]*B[h][j] for h in range(i+1,j))
              for j in range(n)] for i in range(n)]
    counts = sum(map(sum,L)), sum(map(sum,R)), sum(P[i][j]*B[i][j]
                                                    for i,j in combinations(range(n),2))
    print("CANDIDATE a,b,N", (k+1,b,n), "widths", widths,
          "blue row-major little-endian interface masks", masks, "counts", counts, flush=True)
    assert counts == (0,0,0)

def test(k, widths, macros):
    # A macro represents a nonempty chain of full-to-full interfaces.
    # Its first row and last column are blue. It contains a perfect matching:
    # a Hall violation in one interface gives a red (k+1)-clique, and
    # matchings compose. SAT on a macro is only a relaxation, never a witness.
    s,z = widths[0],widths[-1]
    b = len(widths)
    with Solver(name='g4') as sol:
        top = 0
        def alloc(n):
            nonlocal top
            top += n
            return list(range(top-n+1,top+1))
        A = [alloc(u*v) for u,v in zip(widths,widths[1:])]
        C = alloc(s*z)
        def add_tests(ws, ps, xs):
            for c in path_clauses(k,ws,ps):
                sol.add_clause([xs[i] for i in c])
        for g,(u,v,X) in enumerate(zip(widths,widths[1:],A)):
            if g not in macros:
                add_tests((u,v),((0,1),),X)
                continue
            assert u == v == k
            for i in range(k):
                sol.add_clause([X[i]])
                sol.add_clause([X[i*k+k-1]])
            perm = alloc(k*k)
            for i in range(k):
                sol.add_clause(perm[i*k:(i+1)*k])
                for j in range(k):
                    sol.add_clause([-perm[i*k+j],X[i*k+j]])
            for j in range(k):
                for i,l in combinations(range(k),2):
                    sol.add_clause([-perm[i*k+j],-perm[l*k+j]])
        add_tests((s,widths[1],widths[-2],z),((0,1),(2,3),(0,3)),A[0]+A[-1]+C)
        P = A[0]
        for g in range(1,b-1):
            u,v = widths[g:g+2]
            last = (g == b-2)
            Q = C if last else alloc(s*v)
            for i,h,j in product(range(s),range(u),range(v)):
                sol.add_clause([-P[i*u+h],-A[g][h*v+j],(-1 if last else 1)*Q[i*v+j]])
            P = Q
        sol.conf_budget(30000)
        ans = sol.solve_limited()
        if ans and not macros:
            model = set(sol.get_model())
            recount(k,widths,[sum(1<<i for i,x in enumerate(X) if x in model) for X in A])
        return "UNSAT" if ans is False else "UNKNOWN" if ans is None else (
            "RELAXED SAT" if macros else "WITNESS")

def profiles(k):
    D = (k+1)//2
    for ds in range(1,D):
        for dz in range(1,D-ds+1):
            if ds > dz:  # order reflection
                continue
            d = D-ds-dz
            for h in range(d+1):
                deficits = [()] if h == d == 0 else (
                    (p for p in compositions(d,h) if min(p)>0) if h else [])
                for cuts in deficits:
                    for runs in product(range(3),repeat=h+1):
                        widths = [k-ds]
                        macros = []
                        for i,length in enumerate(runs):
                            if length == 2:
                                macros.append(len(widths))
                            widths.extend([k]*length)
                            if i < h:
                                widths.append(k-cuts[i])
                        widths.append(k-dz)
                        if len(widths) < 5 and not macros:
                            continue
                        yield tuple(widths),tuple(macros)

for k in (4,5,6,7):
    start = monotonic()
    stats = Counter()
    for w,m in profiles(k):
        res = test(k,w,m)
        stats[res] += 1
        if res != "UNSAT":
            print("k",k,"widths",w,"macro interface indices",m,res,flush=True)
        if res == "WITNESS":
            break
    print("k",k,"compressed profile results",dict(stats),
          "seconds",round(monotonic()-start,2),flush=True)
    if stats["WITNESS"]:
        break
```
