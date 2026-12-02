```python
from collections import Counter
from itertools import combinations, permutations
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from pysat.solvers import Glucose4, Minisat22

# Small side x,a,b; large side B=y+P; D consists of x and the eight outsiders.
x, a, b, y = range(4)
P = tuple(range(4, 8))
B = (y,) + P
O = tuple(range(8, 16))
D = (x,) + O
V = tuple(range(16))
pairs = tuple(combinations(V, 2))
pe = tuple(combinations(range(4), 2))

# Which Tutte obstructions can an insertion with <=1 common neighbor create?
for sizes in [(1,7), (3,5), (1,1,5), (1,3,3), (1,1,1,3), (1,1,1,1,1)]:
    part = [i for i, size in enumerate(sizes) for _ in range(size)]
    n = len(part)
    possible = set()
    for u,v in combinations(range(n), 2):
        if part[u] == part[v]:
            continue
        if max(n - sizes[part[j]] - int(j in (u,v)) for j in range(n)) <= 5:
            possible.add(sum(k not in (part[u],part[v]) for k in part))
    print("pattern", sizes, "possible common-neighbor counts within pattern:", sorted(possible))

def canon(mask):
    return min(sum(1 << pe.index(tuple(sorted((p[i],p[j]))))
                   for t,(i,j) in enumerate(pe) if mask >> t & 1)
               for p in permutations(range(4)))

def solve_slice(mask):
    pool = IDPool()
    E = {(u,v): pool.id(("E",u,v)) for u,v in pairs}
    def e(u,v):
        return E[min(u,v), max(u,v)]
    cnf = []
    for u in V:
        cnf.extend(CardEnc.atmost([e(u,v) for v in V if v != u], 5,
                                  vpool=pool, encoding=EncType.seqcounter).clauses)
    for u in (x,a,b):
        for v in B:
            cnf.append([-e(u,v)] if (u,v) == (x,y) else [e(u,v)])
    for u in V:
        if u not in (x,y):
            cnf.append([-e(x,u), -e(y,u)])
    for i,(u,v) in enumerate(pe):
        cnf.append([e(P[u],P[v]) if mask >> i & 1 else -e(P[u],P[v])])

    # The saturation constraints below are a relaxation: require witnesses
    # only for insertions az with |N(z) intersect B| <= 1.
    # Since a,b both have exact neighborhood B, az can then only make K3,5.
    # If z were on the 3-side, its two companions would be in B, so the
    # 5-side would include b, which z misses. Thus a is on the 3-side.
    # Each companion sees z and four vertices of B. It cannot be b (misses z)
    # or in B (already sees a,b). It therefore belongs to D minus {z}.
    lights = {}
    helpers = {w: [] for w in D}
    for z in D:
        q = [e(z,v) for v in B]
        # All five B-neighbors would already give K3,5 with a and b.
        cnf.append([-i for i in q])
        light = lights[z] = pool.id(("light",z))
        for i,j in combinations(q,2):
            cnf.append([-light,-i,-j])
        for four in combinations(q,4):
            cnf.append([light,*four])
        choices = []
        for w in D:
            if w == z:
                continue
            h = pool.id(("helper",w,z))
            choices.append(h)
            helpers[w].append(h)
            cnf.append([-h,e(w,z)])
            for u,v in combinations(B,2):  # h => at least four of B
                cnf.append([-h,e(w,u),e(w,v)])
        for omit in range(len(choices)):  # light => at least two companions
            cnf.append([-light] + choices[:omit] + choices[omit+1:])
    for hs in helpers.values():  # only one degree slot outside B
        cnf.extend([[-i,-j] for i,j in combinations(hs,2)])
    for u,v in zip(O,O[1:]):   # outsiders are interchangeable; light ones first
        cnf.append([-lights[v],lights[u]])

    with Glucose4(bootstrap_with=cnf, with_proof=True) as s:
        if s.solve():
            return "RELAXATION SAT", [uv for uv,i in E.items() if i in set(s.get_model())]
        proof = s.get_proof()
    # Independently replay the DRUP additions by unit propagation. Retaining
    # deleted clauses is sound because each addition is verified as implied.
    additions = 0
    empty = False
    with Minisat22(bootstrap_with=cnf) as check:
        for line in proof:
            tok = line.split()
            if not tok or tok[0] == "d":
                continue
            nums = list(map(int,tok))
            assert nums[-1] == 0
            c = nums[:-1]
            ok,_ = check.propagate(assumptions=[-i for i in c])
            assert not ok, ("non-RUP proof step",mask,c)
            check.add_clause(c)
            additions += 1
            empty |= not c
        if not empty:
            # Glucose need not log a contradiction already found on loading.
            assert not check.propagate()[0], ("missing final contradiction", mask)
    return "UNSAT/RUP-checked", additions

def cut_profiles(mask):
    # Independent exhaustive enumeration of the eight 5-bit outsider rows,
    # up to outsider permutation. Bit 0 is y. Only B-to-D incidences matter.
    deg = [sum(bool(mask >> t & 1) for t,edge in enumerate(pe) if i in edge)
           for i in range(4)]
    cap = [3] + [2-d for d in deg]
    if min(cap) < 0:
        return 0, {}
    usage = [tuple(i for i in range(5) if m >> i & 1) for m in range(32)]
    cnt4 = Counter({30:1})  # x sees exactly the four vertices of P
    hist = Counter()
    def visit(lo, rows, nonlight):
        # Unchosen rows are zero. Two helpers have to see the SAME four
        # vertices of B, and each can serve at most one low-incidence z.
        low = 8 - nonlight
        pairs_available = sum(v//2 for v in cnt4.values())
        hist[max(0,low-pairs_available)] += 1
        if rows == 8:
            return
        for m in range(lo,31):  # 31 already forms K3,5; 0 handled by padding
            I = usage[m]
            if any(cap[i] == 0 for i in I):
                continue
            for i in I:
                cap[i] -= 1
            if len(I) == 4:
                cnt4[m] += 1
            visit(m, rows+1, nonlight + (len(I) >= 2))
            if len(I) == 4:
                cnt4[m] -= 1
            for i in I:
                cap[i] += 1
    visit(1,0,0)
    return sum(hist.values()), dict(sorted(hist.items()))

reps = [m for m in range(64) if canon(m) == m]
assert len(reps) == 11
for m in reps:
    count,hist = cut_profiles(m)
    result = solve_slice(m)
    print("P edges", [uv for i,uv in enumerate(pe) if m >> i & 1],
          "cut profiles", count, "guaranteed dispensable az histogram", hist,
          "SAT relaxation:", result, flush=True)
```
