```python
from itertools import combinations
from time import monotonic
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType
from pysat.solvers import Solver

start = monotonic()
V = range(19)
I = range(8)
Z = range(3)
ALL = (1 << 19) - 1
G = (0, 0, 1, 1, 1, 2, 2, 2)
cross = [(8+i, j) for i, j in [(0,2), (1,5), (2,0), (5,1)]]
H = cross + [(8+i, 16+G[i]) for i in I] + [(16+G[i], i) for i in I]
assert len(set(H)) == 20
pool = IDPool()
new = pool.id
cnf = []

def exactly(xs, k):
    if k == 0:
        cnf.extend([[-x] for x in xs])
    elif k == len(xs):
        cnf.extend([[x] for x in xs])
    else:
        cnf.extend(CardEnc.equals(lits=xs, bound=k, vpool=pool,
                                  encoding=EncType.seqcounter).clauses)

def atmost(xs, k):
    cnf.extend(CardEnc.atmost(lits=xs, bound=k, vpool=pool,
                              encoding=EncType.seqcounter).clauses)

# P selects the A source; Q selects the B sink. Leaving a block free
# quantifies over all 70 placements, not just one representative.
P, Q = [new() for _ in I], [new() for _ in I]
exactly(P, 4)
exactly(Q, 4)
E = {}
for i in I:
    for j in I:
        if i != j:
            E[i,j] = new()
            E[8+i,8+j] = new()
            cnf.append([-E[i,j], P[i], -P[j]])
            cnf.append([-E[8+i,8+j], -Q[i], Q[j]])
    for z in Z:
        E[i,16+z] = new()
        E[16+z,8+i] = new()

for u in V:
    dout = 3 if u < 8 else 4
    din = 3 if 8 <= u < 16 else 4
    exactly([x for (a,b),x in E.items() if a == u],
            dout - sum(a == u for a,b in H))
    exactly([x for (a,b),x in E.items() if b == u],
            din - sum(b == u for a,b in H))

# Each light portal interface has a matching saturating Z. Two deletions
# would otherwise separate the A sink from B, or A from the B source.
for block, arc in [(P, lambda i,z: (i,16+z)),
                   (Q, lambda i,z: (16+z,8+i))]:
    M = [[new() for z in Z] for i in I]
    for i in I:
        atmost(M[i], 1)
        for z in Z:
            cnf.extend([[-M[i][z], -block[i]], [-M[i][z], E[arc(i,z)]]])
    for z in Z:
        exactly([M[i][z] for i in I], 1)

# Redundant consequences of the exact degrees in the two dense blocks.
for j in I:
    for block, arc, slack in [
        (P, lambda i: (i,j), sum(b == j for a,b in cross)),
        (Q, lambda i: (8+j,8+i), sum(a == 8+j for a,b in cross))
    ]:
        for C in combinations([i for i in I if i != j], slack+1):
            cnf.append([-block[j]] + [-block[i] for i in C] + [E[arc(i)] for i in C])

# For e=uv, put u in U, v outside U and S, |S|<=2, and forbid
# every other selected arc from U to W=V\(U union S).
activate = []
for e in H:
    u, v = e
    U, S = [new() for _ in V], [new() for _ in V]
    activate.append(U[u])
    atmost(S, 2)
    cnf.extend([[-U[i], -S[i]] for i in V])
    cnf.extend([[-U[v]], [-S[v]]])
    for a,b in H:
        if (a,b) != e:
            cnf.append([-U[a], U[b], S[b]])
    for (a,b),x in E.items():
        cnf.append([-U[a], U[b], S[b], -x])

def bits(m):
    while m:
        t = m & -m
        yield t.bit_length()-1
        m ^= t

def reach(rows, root, keep):
    seen = todo = 1 << root
    while todo:
        t = todo & -todo
        todo ^= t
        fresh = rows[t.bit_length()-1] & keep & ~seen
        todo |= fresh
        seen |= fresh
    return seen

deletions = [sum(1 << i for i in s) for k in (0,1,2) for s in combinations(V,k)]
assert len(deletions) == 191

def certificate(rows):
    cert = {}
    for u in V:
        for v in bits(rows[u]):
            rows[u] ^= 1 << v
            for s in deletions:
                if s & ((1 << u) | (1 << v)):
                    continue
                shore = reach(rows, u, ALL ^ s)
                if not (shore >> v) & 1:
                    cert[u,v] = (s,shore)
                    break
            rows[u] ^= 1 << v
    return cert

def pins(xs, block):
    return [] if block is None else [x if i in block else -x for i,x in enumerate(xs)]

solver = Solver(name='g4', bootstrap_with=cnf)
learned = set()
full_hit = False

def run(label, A, B, needed, seconds):
    global full_hit
    deadline = min(start+275, monotonic()+seconds)
    asm = pins(P,A) + pins(Q,B) + [g if i in needed else -g for i,g in enumerate(activate)]
    rejected = 0
    while monotonic() < deadline:
        solver.conf_budget(1800)
        ans = solver.solve_limited(assumptions=asm)
        if ans is None:
            continue
        if not ans:
            print(label, "UNSAT", "rejected models", rejected, "learned cuts", len(learned), flush=True)
            return "UNSAT"
        pos = set(x for x in solver.get_model() if x > 0)
        arcs = H + [e for e,x in E.items() if x in pos]
        rows, rev = [0]*19, [0]*19
        for u,v in arcs:
            rows[u] |= 1 << v
            rev[v] |= 1 << u
        assert [(rows[u].bit_count(),rev[u].bit_count()) for u in V] == [(3,4)]*8+[(4,3)]*8+[(4,4)]*3
        bad = set()
        for s in deletions:
            keep = ALL ^ s
            root = (keep & -keep).bit_length()-1
            r = reach(rows,root,keep)
            if r != keep:
                bad.add((r,keep ^ r))
            r = reach(rev,root,keep)
            if r != keep:
                bad.add((keep ^ r,r))
        if bad:
            rejected += 1
            before = len(learned)
            for u,w in bad:
                clause = tuple(x for (a,b),x in E.items() if (u >> a)&1 and (w >> b)&1)
                if clause not in learned:
                    assert not any((u >> a)&1 and (w >> b)&1 for a,b in H)
                    solver.add_clause(list(clause))
                    learned.add(clause)
            assert len(learned) > before
            continue
        cert = certificate(rows)
        critical = [i for i,e in enumerate(H) if e in cert]
        assert set(needed) <= set(critical) and len(cert) == 48 + len(critical)
        print(label, "SAT; 191/191 strong; A source", [i for i in I if P[i] in pos],
              "B sink", [i for i in I if Q[i] in pos], "critical heavy indices", critical,
              "out-neighbor masks", rows, flush=True)
        if needed:
            print("required arc: (deleted mask, tail-shore mask)",
                  [(H[i],cert[H[i]]) for i in needed], flush=True)
        if len(critical) == 20:
            full_hit = True
            print("FULL CERTIFICATE (u,v,S_mask,U_mask)", [(u,v,*cert[u,v]) for u,v in sorted(cert)], flush=True)
        return "SAT"
    print(label, "TIME LIMIT, not UNSAT;", rejected, "rejected models;", len(learned), "learned cuts", flush=True)
    return "UNKNOWN"

A0, B0 = {0,1,2,3}, {0,1,5,6}
four, twenty = range(4), range(20)
run("initial/no witnesses", A0, B0, (), 12)
for label,A,B,b4,b20 in [
    ("initial", A0, B0, 18, 19),
    ("vary A only", None, B0, 25, 30),
    ("vary B only", A0, None, 25, 30),
    ("both free", None, None, 49, 64)
]:
    if full_hit:
        break
    r = run(label+"/four", A, B, four, b4)
    if r != "UNSAT" and not full_hit:
        run(label+"/twenty", A, B, twenty, b20)
    elif r == "UNSAT":
        print(label+"/twenty UNSAT by implication", flush=True)
solver.delete()
```
