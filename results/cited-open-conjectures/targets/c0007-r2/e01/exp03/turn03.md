```python
from itertools import combinations
from math import comb
from multiprocessing import get_context
from pathlib import Path
from random import Random
from time import monotonic
import tempfile
import numpy as np
from pysat.solvers import Glucose4

out = Path(tempfile.mkdtemp(prefix="ap422c-", dir=".")).resolve()
V = range(1, 26)
edges = list(combinations(V, 2))
idx = {e: i for i, e in enumerate(edges, 1)}
t = [[0] * 26 for _ in range(26)]
for (a, b), i in idx.items():
    t[a][b] = t[b][a] = i

def cliques():
    for s in combinations(V, 5):
        yield [-idx[e] for e in combinations(s, 2)]

def paths():
    for a,b,c,d,e,f in combinations(V, 6):
        yield [t[a][f], t[b][f], t[b][e], t[c][e], t[c][d]]

def blocks():
    r = Random(422)
    pairs = list(combinations(range(12), 2))
    ans = []
    for _ in range(24):
        r.shuffle(pairs)
        h = {e: i for i,e in enumerate(pairs, 1)}
        with Glucose4() as s:
            for a,b,c in combinations(range(12), 3):
                s.add_clause([-h[a,b], -h[a,c], -h[b,c]])
            for a,b,c,d,e,f in combinations(range(12), 6):
                s.add_clause([h[a,f], h[b,f], h[b,e], h[c,e], h[c,d]])
            s.set_phases([i if r.randrange(2) else -i for i in h.values()])
            assert s.solve()
            model = set(s.get_model())
            ans.append({e for e,i in h.items() if i in model})
    return ans

def seed(pool, r, gap):
    v = [a for a in V if a != gap]
    red = {idx[v[i],v[j]] for i in range(12) for j in range(12,24)}
    for offset in (0,12):
        red.update(idx[v[i+offset],v[j+offset]] for i,j in r.choice(pool))
    for a in v:
        if abs(a-gap) > 4:
            red.add(t[a][gap])
    return [i if i in red else -i for i in range(1,301)]

def verify(model, label):
    red = {e for e,i in idx.items() if i in model}
    kc = sum(all(e in red for e in combinations(s,2)) for s in combinations(V,5))
    pc = 0
    for s in combinations(V,6):
        todo = list(s)
        walk = []
        while todo:
            walk.append(todo.pop(0))
            if todo:
                walk.append(todo.pop())
        pc += all(tuple(sorted(e)) not in red for e in zip(walk,walk[1:]))
    assert kc == pc == 0
    print(label, "CHECKED N25 SAT; lex red mask", hex(sum(1 << (idx[e]-1) for e in red)),
          "red edges", len(red), "red K5", kc, "blue AP6", pc, flush=True)

def full_solver():
    s = Glucose4(with_proof=True)
    s.append_formula(cliques())
    s.append_formula(paths())
    return s

def unrestricted_finish(phases, label):
    with full_solver() as s:
        s.set_phases(phases)
        if s.solve():
            verify(set(s.get_model()), label)
        else:
            p = out / (label + ".drat")
            with p.open("w") as f:
                for line in s.get_proof():
                    print(line, file=f)
            print(label, "UNCHECKED direct-CNF proof", p, p.stat().st_size, flush=True)

def lazy():
    # Unrestricted: every added clause belongs to the direct CNF.
    # Check each complete assignment against *all* omitted clauses.
    r = Random(42201)
    pool = blocks()
    K = np.array(list(cliques()), dtype=np.int16)
    P = np.array(list(paths()), dtype=np.int16)
    assert K.shape == (comb(25,5),10) and P.shape == (comb(25,6),5)
    KI = -K
    phase = seed(pool,r,13)
    best = 10**9
    start = monotonic()
    with Glucose4(with_proof=True, warm_start=True) as s:
        # Declare all variables without excluding any colouring.
        for i in range(1,301):
            s.add_clause([i,-i])
        for step in range(100000):
            bits = np.array([False]+[x>0 for x in phase], dtype=bool)
            badk = np.flatnonzero(bits[KI].all(axis=1))
            badp = np.flatnonzero(~bits[P].any(axis=1))
            score = len(badk)+len(badp)
            if score < best:
                best = score
                if best <= 5 or step % 40 == 0:
                    print("lazy", step, "red cliques", len(badk), "blue paths", len(badp),
                          "seconds", round(monotonic()-start,1), flush=True)
            if not score:
                verify(set(phase), "lazy")
                unrestricted_finish(phase,"lazy-full")
                return
            for src, ids in ((K,badk),(P,badp)):
                for j in r.sample(range(len(ids)),min(80,len(ids))):
                    s.add_clause(src[ids[j]].tolist())
            s.set_phases(phase)
            if not s.solve():
                # Do not infer UNSAT without a proof checked on the original input.
                print("lazy subset UNSAT; retrying directly", flush=True)
                unrestricted_finish(phase,"lazy-direct")
                return
            pos = set(s.get_model())
            phase = [i if i in pos else -i for i in range(1,301)]

def repair():
    # Probe neighbourhoods of two independent 12-vertex seeds to find good
    # polarities. A failed probe is never used as an upper bound. The final
    # proof-logging decision run has neither assumptions nor auxiliary bits.
    r = Random(42202)
    pool = blocks()
    start = monotonic()
    with full_solver() as s:
        for step in range(6000):
            if monotonic()-start > 186:
                break
            gap = r.choice((11,12,13,13,13,14,15))
            phase = seed(pool,r,gap)
            s.set_phases(phase)
            sides = [a for a in V if a != gap]
            left, right = set(sides[:12]), set(sides[12:])
            fringe = r.choice((0,0,1,1,2,3))
            core = set(sides[:12-fringe]+sides[12+fringe:])
            width = r.choice((8,10,12,14,18,25))
            fixed = []
            for (a,b),i in idx.items():
                if a in core and b in core and ((a in left)==(b in left)):
                    fixed.append(phase[i-1])
                elif a in left and b in right and b-a>width:
                    fixed.append(i)
            s.conf_budget(1800)
            res = s.solve_limited(assumptions=fixed)
            if res is True:
                pos = set(s.get_model())
                verify(pos,"repair")
                unrestricted_finish([i if i in pos else -i for i in range(1,301)],"repair-full")
                return
            if step % 200 == 0:
                print("repair probes",step+1,"seconds",round(monotonic()-start,1),flush=True)
    print("repair starting unrestricted direct solve", flush=True)
    unrestricted_finish(seed(pool,r,13),"repair-direct")

if __name__ == "__main__":
    print("Artifacts:", out, flush=True)
    ctx = get_context("fork")
    jobs = [(f.__name__,ctx.Process(target=f)) for f in (lazy,repair)]
    end = monotonic()+282
    for _,p in jobs:
        p.start()
    for _,p in jobs:
        p.join(max(0,end-monotonic()))
    for label,p in jobs:
        if p.is_alive():
            p.terminate()
            p.join()
            print(label,"wall timeout; no conclusion",flush=True)
        elif p.exitcode:
            print(label,"worker failed",p.exitcode,flush=True)
```
