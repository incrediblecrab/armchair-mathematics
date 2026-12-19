```python
from itertools import combinations, product
from pysat.card import CardEnc
from pysat.formula import IDPool
from pysat.solvers import Solver

def fixed_arcs(n):
    return ({(n-3+i, j) for i in range(3) for j in range(i+1)}
            | set(combinations(range(3), 2))
            | set(combinations(range(n-3, n), 2)))

def failed_cut(n, E):
    full = (1 << n) - 1
    F, R = [0]*n, [0]*n
    for u, v in E:
        F[u] |= 1 << v
        R[v] |= 1 << u
    for k in range(3):
        for S in combinations(range(n), k):
            L = full ^ sum(1 << v for v in S)
            for rev, adj in enumerate((F, R)):
                seen = q = L & -L
                while q:
                    b = q & -q
                    new = adj[b.bit_length()-1] & L & ~seen
                    seen |= new
                    q = (q ^ b) | new
                if seen != L:
                    return (L ^ seen, seen) if rev else (seen, L ^ seen)
    return None

def test(role, cap):
    n = len(role)
    fixed = fixed_arcs(n)
    host = sorted(fixed | {(u,v) for u in range(n)
                           for v in range(u+1, min(n,u+cap+1))})
    pool = IDPool()
    a = {e: pool.id() for e in host}
    H = [(u,v) for u,v in host if role[u] == 'P' and role[v] == 'Q']
    assert not (set(H) & fixed)
    cuts = 0

    with Solver(name="g3") as sat:
        for e in fixed:
            sat.add_clause([a[e]])
        for i in range(n):
            for lits, d in (([a[e] for e in host if e[0] == i], 3+(role[i]=='P')),
                            ([a[e] for e in host if e[1] == i], 3+(role[i]=='Q'))):
                if len(lits) < d:
                    sat.add_clause([])
                else:
                    sat.append_formula(CardEnc.equals(lits, bound=d, vpool=pool).clauses)

        def strong_model():
            nonlocal cuts
            while sat.solve():
                pos = set(sat.get_model())
                E = [e for e in host if a[e] in pos]
                cut = failed_cut(n, E)
                if cut is None:
                    return E
                X,Y = cut
                sat.add_clause([a[u,v] for u,v in host if X >> u & 1 and Y >> v & 1])
                cuts += 1
            return None

        if strong_model() is None:
            return "degree/strong infeasible", cuts

        # Each candidate heavy arc has its own separator, but all witnesses
        # constrain the SAME arc variables. Ask even for ONE critical heavy arc.
        flags = []
        for e in H:
            u,v = e
            w = pool.id()
            flags.append(w)
            X,Y,S = ([pool.id() for _ in range(n)] for _ in range(3))
            sat.add_clause([-w, a[e]])
            sat.add_clause([-w, X[u]])
            sat.add_clause([-w, Y[v]])
            for x,y,s in zip(X,Y,S):
                sat.add_clause([-w,x,y,s])
                sat.add_clause([-x,-y])
                sat.add_clause([-x,-s])
                sat.add_clause([-y,-s])
            sat.append_formula(CardEnc.atmost(S, bound=2, vpool=pool).clauses)
            for (i,j), t in a.items():
                if (i,j) != e:
                    sat.add_clause([-X[i], -t, -Y[j]])

            # Valid projection: after removing e, every non-B vertex still
            # has >=3 forward exits. If max(X) is non-B, one exit avoids S
            # and must enter Y. Dually min(Y) must be in A.
            sat.add_clause([-w, *X[-3:]])
            sat.add_clause([-w, *Y[:3]])
        sat.add_clause(flags)
        E = strong_model()
        if E is not None:
            print("Unexpected witness model:", role, cap, sorted(E), flush=True)
            raise AssertionError("inspect the selected heavy arc")
        return "strong; no critical heavy arc possible", cuts

# Independent exhaustive check of the projection. Every partition with
# X meeting B and Y meeting A must already cross a FIXED (nonheavy) arc.
F = fixed_arcs(6)
hist = {}
for lab in product("XSY", repeat=6):
    s = lab.count("S")
    if s <= 2 and "X" in lab[3:] and "Y" in lab[:3]:
        crossings = sum(lab[i]=="X" and lab[j]=="Y" for i,j in F)
        hist[s,crossings] = hist.get((s,crossings),0) + 1
print("End-partition certificate: (#end deletions, #eligible partitions, min fixed crossings)")
for s in range(3):
    ks = [k for t,k in hist if t==s]
    print(s, sum(hist[s,k] for k in ks), min(ks), flush=True)
    assert min(ks) > 0

for n in (18,20):
    for cap in (6,n-1):
        for pair in ("PQ","QP"):
            base = pair*((n-6)//2)
            result = []
            cut_count = 0
            for i in (range(len(base)) if cap==6 else [0]):
                mid = base if i==0 else base[:i-1]+base[i]+base[i-1]+base[i+1:]
                status,c = test("PPP"+mid+"QQQ", cap)
                result.append("N" if status.startswith("strong;") else "-")
                cut_count += c
            print(n, cap, pair, "".join(result), "violated connectivity cuts", cut_count,
                  flush=True)
```
