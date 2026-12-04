```python
from collections import Counter
from itertools import combinations
from pathlib import Path
from tempfile import mkdtemp
from time import monotonic
from shutil import which
from pysat.solvers import Minisat22, Glucose3
import hashlib
import json

start = monotonic()
print("Available generators/compiler:", {k: which(k) for k in ("plantri", "g++", "clang++")}, flush=True)

K4 = ((1, 2, 3), (2, 0, 3), (0, 1, 3), (0, 2, 1))
expected = {4: 1, 5: 1, 6: 2, 7: 5, 8: 14, 9: 50, 10: 233, 11: 1249, 12: 7595}
pairs = tuple(combinations(range(4), 2))

def validate_sphere(R):
    n = len(R)
    assert sum(map(len, R)) == 6*n-12
    for v, row in enumerate(R):
        assert len(row) == len(set(row)) and v not in row and len(row) >= 3
        for i, u in enumerate(row):
            w = row[(i+1) % len(row)]
            assert R[u][(R[u].index(w)+1) % len(R[u])] == v

def expansions(R):
    # Inverse of deleting a minimum-degree vertex and fanning its hole.
    n = len(R)
    D = tuple(map(len, R))
    for d in range(3, 6):
        low = {v for v in range(n) if D[v] < d}
        if min(D) < d-1 or len(low) > (3 if d == 3 else 2):
            continue
        for a, row in enumerate(R):
            if len(row) < d-1 or D[a]+4-d < d:
                continue
            rr = row+row
            for i in range(len(row)):
                z = rr[i:i+d-1]
                if d == 3 and a > min(z):
                    continue
                if d == 4 and a > z[1]:
                    continue
                if low.difference((a, z[0], z[-1])):
                    continue
                P = (a,)+z
                T = list(R)
                T[a] = tuple(x for x in R[a] if x not in z[1:-1])
                for x in z[1:-1]:
                    T[x] = tuple(y for y in R[x] if y != a)
                for j, x in enumerate(P):
                    r = T[x]
                    k = r.index(P[(j+1) % d])+1
                    assert r[k % len(r)] == P[j-1]
                    T[x] = r[:k]+(n,)+r[k:]
                yield tuple(T)+(P,)

def canonical(R):
    # A directed edge and a choice of orientation determine a BFS labeling.
    # Minimize over invariantly selected flags, retaining all minimizing flags
    # to recover the full automorphism action, including reflections.
    n = len(R)
    D = list(map(len, R))
    mult = Counter(D)
    rootdeg = min(mult, key=lambda k: (k*mult[k], k))
    flags = []
    top = (-1, -1)
    for a, r in enumerate(R):
        if D[a] != rootdeg:
            continue
        for i, b in enumerate(r):
            for s in (1, -1):
                key = D[b], D[r[(i+s) % len(r)]]
                if key > top:
                    top, flags = key, []
                if key == top:
                    flags.append((a, b, s))
    rev = tuple(r[::-1] for r in R)
    best = None
    orders = []
    for a, b, s in flags:
        rows = R if s == 1 else rev
        num = [-1]*n
        num[a] = 0
        order, anchor = [a], [b]
        code = bytearray()
        for j, v in enumerate(order):
            r = rows[v]
            i = r.index(anchor[j])
            code.append(len(r))
            for w in r[i:]+r[:i]:
                if num[w] < 0:
                    num[w] = len(order)
                    order.append(w)
                    anchor.append(v)
                code.append(num[w])
        assert len(order) == n
        if best is None or code < best:
            best, orders = code, [order]
        elif code == best:
            orders.append(order)
    seen, reps = set(), []
    for j, v in enumerate(orders[0]):
        if v not in seen:
            orbit = {o[j] for o in orders}
            assert not seen.intersection(orbit)
            seen.update(orbit)
            reps.append(v)
    assert len(seen) == n
    return bytes(best), reps

def disk(R, v):
    keep = [w for w in range(len(R)) if w != v]
    label = {w: i for i, w in enumerate(keep)}
    T = [tuple(label[x] for x in R[w] if x != v) for w in keep]
    outer = tuple(label[x] for x in R[v])
    return T, outer

def make_cnf(T):
    C = []
    for i, row in enumerate(T):
        x = tuple(range(4*i+1, 4*i+5))
        C.append(x)
        C.extend((-x[a], -x[b]) for a, b in pairs)
        if len(row) == 2:
            u, v = row
            C.extend((-4*u-c-1, -4*v-c-1) for c in range(4))
        elif len(row) >= 3:
            # As the forbidden pair varies, its complement runs over all pairs.
            C.extend([4*w+c+1 for w in row for c in p] for p in pairs)
    return C

def save_rejection(T, outer):
    out = Path(mkdtemp(prefix="disk-rejection-"))
    obj = {"rotation": T, "adjacency": [sorted(r) for r in T], "outer_cycle": outer}
    (out/"disk.json").write_text(json.dumps(obj))
    print("REJECTION TO CERTIFY", obj, "directory", str(out), flush=True)

    # Independent formula, with different variable numbering and explicit
    # neighborhood-presence indicators in both directions.
    n = len(T)
    X = lambda v, c: 1+n*c+v
    Y = lambda v, c: 1+4*n+n*c+v
    F = []
    for v in range(n):
        xx = [X(v, c) for c in range(4)]
        F.append(xx)
        for a, b in combinations(xx, 2):
            F.append([-a, -b])
        yy = [Y(v, c) for c in range(4)]
        for c, y in enumerate(yy):
            nb = [X(w, c) for w in obj["adjacency"][v]]
            F.append([-y]+nb)
            F.extend([y, -t] for t in nb)
        k = min(len(obj["adjacency"][v]), 3)
        F.extend(list(q) for q in combinations(yy, 5-k))
    dimacs = f"p cnf {8*n} {len(F)}\n"+"".join(" ".join(map(str,q))+" 0\n" for q in F)
    (out/"independent.cnf").write_text(dimacs)
    with Glucose3(bootstrap_with=F, with_proof=True) as S:
        assert S.solve() is False, "Independent encoding disagrees"
        proof = S.get_proof()
    if not proof or proof[-1].strip() != "0":
        proof = list(proof or [])+["0"]

    # Independently check every added clause by reverse unit propagation.
    # Keeping deleted clauses is sound because all retained additions are proved.
    def rup(db, clause):
        assigned = {-x for x in clause}
        if any(-x in assigned for x in assigned):
            return True
        while True:
            old = len(assigned)
            for q in db:
                if any(x in assigned for x in q):
                    continue
                left = [x for x in q if -x not in assigned]
                if not left:
                    return True
                if len(left) == 1:
                    assigned.add(left[0])
            if len(assigned) == old:
                return False
    db = list(F)
    for line in proof:
        if line.startswith("d "):
            continue
        vals = list(map(int, line.split()))
        assert vals[-1] == 0 and rup(db, vals[:-1]), ("Unverified step", line)
        db.append(vals[:-1])
    assert db[-1] == []
    raw = ("\n".join(proof)+"\n").encode()
    (out/"refutation.drup").write_bytes(raw)
    print("CHECKED UNSAT", "proof lines", len(proof), "SHA256", hashlib.sha256(raw).hexdigest(), flush=True)

def check(T, outer):
    with Minisat22(bootstrap_with=make_cnf(T)) as S:
        if not S.solve():
            save_rejection(T, outer)
            raise SystemExit
        true = {x for x in S.get_model() if x > 0}
    assignment = []
    for i in range(len(T)):
        c, = [c for c in range(4) if 4*i+c+1 in true]
        assignment.append(c)
    deficit = sum(max(0, min(len(row), 3)-len({assignment[u] for u in row})) for row in T)
    assert deficit == 0

def run():
    code, reps = canonical(K4)
    layer = {code: (K4, reps)}
    total = 0
    for n in range(4, 13):
        assert len(layer) == expected[n], (n, len(layer), expected[n])
        hist = Counter()
        for R, reps in layer.values():
            validate_sphere(R)
            for v in reps:
                T, outer = disk(R, v)
                check(T, outer)
                hist[len(outer)] += 1
            if monotonic()-start > 268:
                print("TIME STOP: partial disk order", n-1, "checked", sum(hist.values()), flush=True)
                return
        total += sum(hist.values())
        print("EXHAUSTED disk order", n-1, "spheres", len(layer), "orbit disks", sum(hist.values()),
              "by boundary length", sorted(hist.items()), "cumulative SAT", total,
              "elapsed", round(monotonic()-start, 1), flush=True)
        if n == 12:
            break
        nxt = {}
        for R, _ in layer.values():
            for T in expansions(R):
                code, reps = canonical(T)
                if code not in nxt:
                    nxt[code] = (T, reps)
            if monotonic()-start > 268:
                print("TIME STOP during generation of sphere order", n+1, flush=True)
                return
        layer = nxt

run()
```
