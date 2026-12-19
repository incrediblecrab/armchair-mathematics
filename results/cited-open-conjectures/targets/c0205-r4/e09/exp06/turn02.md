```python
from itertools import combinations, permutations, product
from collections import Counter
from hashlib import sha256
from time import monotonic
from pysat.card import CardEnc, EncType
from pysat.solvers import Glucose4, Minisat22

start = monotonic()
V = range(9)
X, Y = {1, 3, 4, 8}, {2, 5, 7}
P = (1, 5)
E = [(u, v) for u in V for v in V if u != v
     and (u not in X or v not in Y or (u, v) == P)]
M = len(E)
pid = E.index(P) + 1

def mask(it):
    return sum(1 << v for v in it)

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length() - 1
        m ^= b

G = []
for a, b, c in product(permutations((3, 4, 8)), permutations((0, 6)),
                       permutations((2, 7))):
    g = list(V)
    for i, j in zip((3, 4, 8, 0, 6, 2, 7), a + b + c):
        g[i] = j
    G.append([mask(g[i] for i in bits(m)) for m in range(512)])
orbits = Counter()
for t in combinations(V, 3):
    for h in combinations(sorted(set(V) - Y), 3):
        T, H = mask(t), mask(h)
        orbits[min((g[T], g[H]) for g in G)] += 1
order = sorted(orbits)
assert len(order) == 210 and sum(orbits.values()) == 1680

raw = []
for K in range(512):
    if K.bit_count() > 2:
        continue
    rem = 511 ^ K
    U = (rem - 1) & rem
    while U:
        W = rem ^ U
        C = mask(i for i, (u, v) in enumerate(E) if U >> u & 1 and W >> v & 1)
        if not (C >> (pid - 1) & 1):
            raw.append((U, W, 2 - K.bit_count(), C))
        U = (U - 1) & rem

def formula(T, H):
    cuts = sorted({C for U, W, b, C in raw
                   if min((T & U).bit_count(), (H & W).bit_count()) <= b},
                  key=lambda c: (c.bit_count(), c))
    incidence = [0] * M
    for j, C in enumerate(cuts):
        for i in bits(C):
            incidence[i] |= 1 << j
    minimal = []
    removed = 0
    for j, C in enumerate(cuts):
        if not (removed >> j & 1):
            minimal.append(C)
            supersets = (1 << len(cuts)) - 1
            for i in bits(C):
                supersets &= incidence[i]
            removed |= supersets
    oh = [M + 1 + v for v in V]
    ih = [M + 10 + v for v in V]
    f = [[pid], [oh[1]], [ih[5]]]
    for v in V:
        f.append([oh[v], ih[v]])
        for end, ports, high in ((0, T, oh[v]), (1, H, ih[v])):
            ls = [i + 1 for i, e in enumerate(E) if e[end] == v]
            d = 3 - (ports >> v & 1)
            f.extend(map(list, combinations(ls, len(ls) - d + 1)))
            f.extend([-high, *q] for q in combinations(ls, len(ls) - d))
            f.extend([high, *(-a for a in q)] for q in combinations(ls, d + 1))
    top = M + 18
    private = [[] for _ in E]
    for C in minimal:
        ls = [i + 1 for i in bits(C)]
        f.append(ls)
        top += 1
        z = top
        # Unlike the first run, don't screen any candidate crossing by degree.
        # z certifies that this cut has at most one selected crossing.
        f.extend([-z, -a, -b] for a, b in combinations(ls, 2))
        for a in ls:
            private[a - 1].append(z)
    bad = []
    for i, (u, v) in enumerate(E):
        if i + 1 != pid:
            top += 1
            bad.append(top)
            f.append([-(i + 1), -oh[u], -ih[v], top, *private[i]])
    return f, bad, top

def bounded(f, bad, top, b):
    if b == 0:
        return f + [[-a] for a in bad]
    return f + CardEnc.atmost(bad, bound=b, top_id=top, encoding=EncType.seqcounter).clauses

def verify_unsat(f, proof, digest, key):
    # Independent engine; no SAT search in the checker. Ignoring deletions is
    # sound: every accepted addition must follow by unit propagation.
    additions = 0
    digest.update(("%s\n" % (key,)).encode())
    with Minisat22(bootstrap_with=f) as ck:
        for line in list(proof) + ["0"]:
            if line.startswith("d"):
                continue
            ls = list(map(int, line.split()))
            assert ls.pop() == 0
            ok, _ = ck.propagate(assumptions=[-a for a in ls])
            if ok and ck.get_status() is not False:
                raise RuntimeError(("non-RUP clause", key, ls))
            digest.update((" ".join(map(str, ls + [0])) + "\n").encode())
            ck.add_clause(ls)
            additions += 1
    return additions

deletions = [mask(s) for j in range(3) for s in combinations(range(18), j)]
allv = (1 << 18) - 1

def reach(out, u, allowed):
    r = q = 1 << u
    while q:
        b = q & -q
        q ^= b
        n = out[b.bit_length() - 1] & allowed & ~r
        q |= n
        r |= n
    return r

def full_check(local, T, H):
    t, h = tuple(bits(T)), tuple(bits(H))
    for tp, hp in product(permutations(t), permutations(h)):
        arcs = (local + [(9 + v, 9 + u) for u, v in local]
                + [(u, 9 + v) for u, v in zip(t, tp)]
                + [(9 + u, v) for u, v in zip(h, hp)])
        out = [mask(v for a, v in arcs if a == u) for u in range(18)]
        inc = [mask(a for a, v in arcs if v == u) for u in range(18)]
        deg = [(inc[u].bit_count(), out[u].bit_count()) for u in range(18)]
        assert all(min(d) >= 3 and d != (3, 3) for d in deg)
        for s in deletions:
            allowed = allv ^ s
            root = (allowed & -allowed).bit_length() - 1
            if reach(out, root, allowed) != allowed or reach(inc, root, allowed) != allowed:
                break
        else:
            dispensable = []
            for u, v in arcs:
                out[u] ^= 1 << v
                for s in deletions:
                    if not s & ((1 << u) | (1 << v)):
                        if not (reach(out, u, allv ^ s) >> v & 1):
                            break
                else:
                    dispensable.append((u, v))
                out[u] ^= 1 << v
            return out, len(arcs), deg, dispensable
    return None

for budget in range(5):
    digest = sha256()
    additions = 0
    status = Counter()
    weight = Counter()
    example = None
    for T, H in order:
        if monotonic() - start > 264:
            break
        f, bad, top = formula(T, H)
        f = bounded(f, bad, top, budget)
        with Glucose4(bootstrap_with=f, with_proof=True) as solver:
            solver.conf_budget(30000)
            ans = solver.solve_limited()
            status[str(ans)] += 1
            weight[str(ans)] += orbits[T, H]
            if ans is False:
                additions += verify_unsat(f, solver.get_proof(), digest, (T, H, budget))
            if ans and example is None:
                m = set(solver.get_model())
                local = [e for i, e in enumerate(E, 1) if i in m]
                ex = full_check(local, T, H)
                if ex is not None:
                    example = ex
                    print("connected splice, budget per bag:", budget,
                          "T,H:", tuple(bits(T)), tuple(bits(H)),
                          "adjacency masks:", ex[0], "arcs:", ex[1],
                          "(in,out):", ex[2], "connectivity: 172/172",
                          "dispensable arcs:", ex[3], flush=True)
                    assert len(ex[3]) <= 2 * budget
    print("local budget:", budget, "orbits:", dict(status), "labeled:", dict(weight),
          "RUP checks incl. final contradiction:", additions, "proof digest:", digest.hexdigest(),
          "elapsed:", round(monotonic() - start, 1), flush=True)
    if sum(status.values()) < len(order) or example is not None or status["None"]:
        break
```
