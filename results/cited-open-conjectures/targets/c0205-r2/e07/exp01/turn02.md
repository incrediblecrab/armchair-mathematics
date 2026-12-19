```python
from pathlib import Path

work = Path("/tmp/heavy10-g8mxsf7f")
source = r'''
import json
import pickle
import time
from collections import Counter
from functools import lru_cache
from itertools import combinations
from pathlib import Path
from pysat.solvers import Solver

work = Path(__file__).resolve().parent
with (work / "screen.pkl").open("rb") as f:
    Ps, survivors, shapes = pickle.load(f)

pc = int.bit_count

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length() - 1
        m ^= b

def unions(rows):
    a = [0] * (1 << len(rows))
    for m in range(1, len(a)):
        b = m & -m
        a[m] = a[m ^ b] | rows[b.bit_length()-1]
    return a

lift = [sum(1 << (7*i) for i in bits(I)) for I in range(128)]
Wlist = {(ban,t): [w for w in range(128) if pc(w) == t and not w & ban]
         for ban in range(8) for t in range(8)}

@lru_cache(None)
def zeros(d, I, ban, t):
    if t > 7:
        return ()
    valid = shapes[d][I]
    return tuple(lift[I]*w for w in Wlist[ban,t]
                 if (pc(w & 7), pc(w >> 3)) in valid)

@lru_cache(None)
def geometry(H):
    out = {(i,j): [] for i,r in enumerate(H) for j in bits(r)}
    for I in range(1,128):
        seen = rep = 0
        for i in bits(I):
            rep |= seen & H[i]
            seen |= H[i]
        missing = 31 ^ seen
        for j in bits(seen & ~rep):
            i = next(i for i in bits(I) if H[i] >> j & 1)
            s = missing
            while True:
                out[i,j].append((I, s | (1 << j)))
                if not s:
                    break
                s = (s-1) & missing
    return out

@lru_cache(None)
def low_rows(P):
    return tuple(sum(1 << r for r,p in enumerate(P) if not p & J)
                 for J in range(32))

def var(i,j):
    return 1 + 7*i + j

@lru_cache(None)
def base(d):
    clauses = []
    def exact(lits, k):
        clauses.extend([-v for v in c] for c in combinations(lits,k+1))
        clauses.extend(list(c) for c in combinations(lits,len(lits)-k+1))
    for i in range(7):
        exact([var(i,j) for j in range(7)], d[i])
    for j in range(7):
        exact([var(i,j) for i in range(7)], 3 if j < 3 else 4)

    # Seven covered rows and at most one selected entry in each of
    # seven columns force a perfect matching contained in Q.
    for i in range(7):
        clauses.append([49+var(i,j) for j in range(7)])
        for j in range(7):
            clauses.append([-(49+var(i,j)), var(i,j)])
    for j in range(7):
        for i,k in combinations(range(7),2):
            clauses.append([-(49+var(i,j)), -(49+var(k,j))])

    # The four unmatched low Y columns can be sorted independently of H,P.
    last = 98
    for j in range(3,6):
        guard = []
        for i in range(7):
            a,b = var(i,j),var(i,j+1)
            clauses.append(guard + [a,-b])
            if i < 6:
                last += 1
                clauses.append(guard + [a,b,last])
                clauses.append(guard + [-a,-b,last])
                guard = [-last]
    return clauses,last

def witness_cnf(H,P):
    d = tuple(5-pc(r) for r in H)
    U = low_rows(P)
    clauses,last = base(d)
    clauses = clauses.copy()
    selector = {}
    for options in geometry(H).values():
        masks = set()
        for I,J in options:
            u = U[J]
            t = 10-pc(I)-pc(J)-pc(u)
            if t <= 0:
                break
            # Keep all of U: dropping a row to retain its F-partner
            # never increases the count. Choose exactly t extra columns.
            masks.update(zeros(d,I,u & 7,t))
        else:
            if not masks:
                return None
            if len(masks) <= 160:
                minimal = []
                for m in sorted(masks,key=pc):
                    if not any((s & m) == s for s in minimal):
                        minimal.append(m)
                masks = minimal
            choices = []
            for m in masks:
                if m not in selector:
                    last += 1
                    selector[m] = last
                    clauses.extend([-last,-(b+1)] for b in bits(m))
                choices.append(selector[m])
            clauses.append(choices)
    return clauses

def empty_rectangles(H,P,Q):
    hu,pu,qu = unions(H),unions(P),unions(Q)
    bad = set()
    for I in range(128):
        for a in range(32):
            if not (a or I):
                continue
            x = 31 ^ (hu[I] | pu[a])
            w = 127 ^ (qu[I] | (a & 7))
            if (x or w) and pc(I)+pc(a)+pc(x)+pc(w) >= 10:
                # The only variable entries in this empty rectangle are
                # Q[I,w]. Every strongly 3-connected completion must hit it.
                bad.add(lift[I]*w)
    return bad

def solve(H,P):
    cnf = witness_cnf(H,P)
    if cnf is None:
        return None,None,0
    first = None
    models = 0
    with Solver(name="g4",bootstrap_with=cnf) as sat:
        while sat.solve():
            pos = {v for v in sat.get_model() if 1 <= v <= 49}
            Q = tuple(sum(1 << j for j in range(7) if var(i,j) in pos)
                      for i in range(7))
            models += 1
            if first is None:
                first = Q
            bad = empty_rectangles(H,P,Q)
            if not bad:
                return first,Q,models
            if 0 in bad:
                break
            for m in bad:
                sat.add_clause([b+1 for b in bits(m)])
    return first,None,models

def matching(rows):
    def rec(i,used):
        if i == len(rows):
            return ()
        for j in bits(rows[i] & ~used):
            rest = rec(i+1,used | (1 << j))
            if rest is not None:
                return (j,)+rest
        return None
    return rec(0,0)

def certificate(H,P,Q):
    mx,my = matching(P),matching(Q)
    assert mx is not None and my is not None
    diag = mx + tuple(5+j for j in my)
    full = [p | ((1 << (5+i)) if i < 3 else 0) for i,p in enumerate(P)]
    full += [h | (q << 5) for h,q in zip(H,Q)]
    adj = []
    for u,row in enumerate(full):
        m = sum(1 << v for v,c in enumerate(diag) if row >> c & 1)
        assert m >> u & 1
        adj.append(m ^ (1 << u))
    indeg = [sum(r >> j & 1 for r in adj) for j in range(12)]
    assert sorted(indeg[:5]) in ([4,4,4,4,6],[4,4,4,5,5])
    assert indeg[5:] == [3]*7 and list(map(pc,adj)) == [3]*5+[4]*7
    U,qu = low_rows(P),unions(Q)
    scores = [max(pc(I)+pc(J)+pc(U[J])+pc(127 & ~qu[I] & ~(U[J]&7))
                  for I,J in opts) for opts in geometry(H).values()]
    assert len(scores) == 10 and min(scores) >= 10

    def reachable(rows,u,S):
        seen = todo = 1 << u
        while todo:
            b = todo & -todo
            new = rows[b.bit_length()-1] & ~(seen | S)
            todo = (todo ^ b) | new
            seen |= new
        return seen

    cuts = sorted((s for s in range(4096) if pc(s) <= 2),key=lambda s:(pc(s),s))
    good = [0,0,0]
    failure = None
    for S in cuts:
        live = 4095 ^ S
        for u in bits(live):
            missed = live & ~reachable(adj,u,S)
            if missed:
                if failure is None:
                    failure = [list(bits(S)),u,next(bits(missed))]
                break
        else:
            good[pc(S)] += 1
    arcs,sep = [],[]
    for u,r in enumerate(adj):
        for v in bits(r):
            arcs.append([u,v])
            removed = adj.copy()
            removed[u] ^= 1 << v
            S = next(s for s in cuts if not s & ((1 << u)|(1 << v))
                     and not reachable(removed,u,s) & (1 << v))
            sep.append(list(bits(S)))
    return dict(H=H,P=P,Q=Q,diagonal=diag,arcs=arcs,indegrees=indeg,
                strong_deletion_counts=good,first_failed_reachability=failure,
                heavy_rectangle_maxima=scores,arc_separators=sep)

def scan(seconds=225):
    start = time.monotonic()
    log = work / "shared-q-results.jsonl"
    certs = work / "certificates.jsonl"
    records = [json.loads(s) for s in log.read_text().splitlines()] if log.exists() else []
    done = {(r[0],r[1]) for r in records}
    exhausted = True
    with log.open("a", buffering=1) as out, certs.open("a", buffering=1) as archive:
        for ih,(H,pool) in enumerate(survivors):
            for ip in bits(pool):
                if (ih,ip) in done:
                    continue
                q0,q3,models = solve(H,Ps[ip])
                for q in dict.fromkeys((q0,q3)):
                    if q is None:
                        continue
                    c = certificate(H,Ps[ip],q)
                    assert (c["strong_deletion_counts"] == [1,12,66]) == (q == q3)
                    archive.write(json.dumps([ih,ip,c])+"\n")
                row = [ih,ip,q0,q3,models]
                out.write(json.dumps(row)+"\n")
                records.append(row)
                if q3 is not None or time.monotonic()-start >= seconds:
                    exhausted = False
                    break
            if not exhausted:
                break
    print("Completed (H,P):",len(records),"of",sum(pc(b) for _,b in survivors))
    print("Witness UNSAT / witnesses but no strong completion / certified counterexample:",
          sum(r[2] is None for r in records),
          sum(r[2] is not None and r[3] is None for r in records),
          sum(r[3] is not None for r in records))
    print("Distinct H with ten simultaneous witnesses:",
          len({r[0] for r in records if r[2] is not None}))
    print("Number of SAT models subjected to the empty-rectangle test:",
          sum(r[4] for r in records))
    if any(r[2] is not None for r in records):
        with certs.open() as f:
            first = None
            for line in f:
                item = json.loads(line)
                if first is None:
                    first = item
                if item[2]["first_failed_reachability"] is None:
                    first = item
                    break
        print("Certificate (separators are in arc-list order):",json.dumps(first))
    print("Elapsed seconds:",round(time.monotonic()-start,1),flush=True)

if __name__ == "__main__":
    scan()
'''
script = work / "shared_q.py"
with script.open("x") as f:
    f.write(source)
import runpy
runpy.run_path(str(script), run_name="__main__")
```
