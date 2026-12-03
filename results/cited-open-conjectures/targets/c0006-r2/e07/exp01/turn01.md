```python
from pathlib import Path
from tempfile import mkdtemp

work = Path(mkdtemp(prefix="mc4-ap9-parent-"))
print("Workspace:", work, flush=True)
src = r'''
from itertools import combinations, combinations_with_replacement, groupby, islice
from math import comb
from pathlib import Path
from time import monotonic
import pickle
from pysat.solvers import Minisat22

ROOT = Path(__file__).parent
P = [int(x, 16) for x in
     "2dffc0 3ffe00 1fff00 5bff8 3ffc0 16ffe b7ff ff80 7fd0 3fe0 ff0 fc0 7e0 290 1c8 a4 52 29 0 0 0 0 0 0".split()]
SEED = (1, 8, 9, 14)  # numbers of old vertices before each new vertex
GAPS = [SEED] + [g for g in combinations_with_replacement(range(25), 4) if g != SEED]
assert len(GAPS) == comb(28, 4) == 20475

def parent(i, j):
    i, j = sorted((i, j))
    return (P[i] >> (j-i-1)) & 1

assert len(P) == 24 and sum(x.bit_count() for x in P) == 158
F = [(i, j) for j in range(24, 28) for i in range(j)]
V = {e: k for k, e in enumerate(F, 1)}
assert len(V) == 102

def ge(a, h):
    # Gap of new vertex 24+a is >= h, for 1 <= h <= 24.
    assert 0 <= a < 4 and 1 <= h <= 24
    return 103 + 24*a + h-1

def assumptions(g):
    return [v for a, h in enumerate(g)
            for v in ([ge(a,h)] if h else []) + ([-ge(a,h+1)] if h < 24 else [])]

def order(g):
    return sorted(range(24+len(g)),
                  key=lambda v: (v, 1, 0) if v < 24 else (g[v-24], 0, v))

def adjacency(ids, model):
    n = len(ids)
    R = [0]*n
    for j in range(n):
        for i in range(j):
            x, y = sorted((ids[i], ids[j]))
            if (parent(x,y) if y < 24 else V[x,y] in model):
                R[i] |= 1 << j
                R[j] |= 1 << i
    return R

def bits(x):
    while x:
        b = x & -x
        yield b.bit_length()-1
        x ^= b

def redcopies(R):
    for a, row in enumerate(R):
        for d in bits(row >> (a+3) << (a+3)):
            inside = ((1 << d)-1) ^ ((1 << (a+1))-1)
            for b in bits(row & inside):
                for c in bits(R[b] & R[d] & inside & (-2 << b)):
                    yield (a,b,c,d)

def bluecopies(R):
    n = len(R)
    full = (1 << n)-1
    B = [full ^ r ^ (1 << i) for i,r in enumerate(R)]
    # L[m][i] lists right endpoints j of left-starting paths;
    # Q[m][j] lists left endpoints i of right-starting paths.
    L = {2: [b & (-2 << i) for i,b in enumerate(B)]}
    Q = {2: [b & ((1 << j)-1) for j,b in enumerate(B)]}
    for m in range(3,10):
        left = [0]*n
        right = [0]*n
        for j, mask in enumerate(Q[m-1]):
            if mask:
                left[mask.bit_length()-1] |= 1 << j
        for i, mask in enumerate(L[m-1]):
            if mask:
                right[(mask & -mask).bit_length()-1] |= 1 << i
        L[m], Q[m] = [0]*n, [0]*n
        acc = 0
        for i in reversed(range(n)):
            L[m][i] = acc & L[2][i]
            acc |= left[i]
        acc = 0
        for j in range(n):
            Q[m][j] = acc & Q[2][j]
            acc |= right[j]
    def walk(i,j,m,left):
        if m == 2:
            yield (i,j) if left else (j,i)
        elif left:
            for t in bits(Q[m-1][j] & (-2 << i)):
                for tail in walk(t,j,m-1,False):
                    yield (i,) + tail
        else:
            for t in bits(L[m-1][i] & ((1 << j)-1)):
                for tail in walk(i,t,m-1,True):
                    yield (j,) + tail
    for i, mask in enumerate(L[9]):
        for j in bits(mask):
            yield from walk(i,j,9,True)

def direct(R):
    # Independent exhaustive subset check, no path recurrence.
    n = len(R)
    A = [[(r >> j) & 1 for j in range(n)] for r in R]
    nr = sum(A[a][b] and A[b][c] and A[c][d] and A[a][d]
             for a,b,c,d in combinations(range(n),4))
    nb = sum(not (A[a][i] or A[b][i] or A[b][h] or A[c][h] or
                  A[c][g] or A[d][g] or A[d][f] or A[e][f])
             for a,b,c,d,e,f,g,h,i in combinations(range(n),9))
    return (comb(n,4), nr, comb(n,9), nb)

def obstruction(ids, path, red):
    p = tuple(ids[i] for i in path)
    edges = zip(p, p[1:] + (p[:1] if red else ()))
    free = []
    for x,y in edges:
        x,y = sorted((x,y))
        if y >= 24:
            free.append(-V[x,y] if red else V[x,y])
        else:
            assert parent(x,y) == red
    assert free, ("old-only obstruction", p)
    # Guard only comparisons needed to keep this ordered copy.
    s = [ids[i] for i in sorted(path)]
    guards = []
    for x,y in zip(s,s[1:]):
        if x < 24 <= y:
            guards.append(-ge(y-24,x+1))
        elif y < 24 <= x:
            guards.append(ge(x-24,y+1))
    return tuple(sorted(free+guards))

def seedmodel():
    clones = list(range(24)) + [h-1 for h in SEED]
    return {V[x,y] for x,y in F
            if clones[x] != clones[y] and parent(clones[x],clones[y])}

def single_clauses():
    # Separate all one-new-vertex copies in two trials per gap: all
    # incident edges red, then all blue. Merge adjacent valid gaps.
    where = {}
    for h in range(25):
        ids = order((h,))
        for red, gen in [(True,redcopies),(False,bluecopies)]:
            R = adjacency(ids, set(V.values()) if red else set())
            for p in gen(R):
                c = tuple(v for v in obstruction(ids,p,red) if abs(v) <= 102)
                where.setdefault(c,set()).add(h)
    out = set()
    for c, hs in where.items():
        for _, grp in groupby(enumerate(sorted(hs)), lambda ih: ih[1]-ih[0]):
            run = [h for _,h in grp]
            lo,hi = run[0],run[-1]
            for a in range(4):
                terms = []
                for v in c:
                    old,new = F[abs(v)-1]
                    assert new == 24
                    terms.append((1 if v>0 else -1)*V[old,24+a])
                if lo: terms.append(-ge(a,lo))
                if hi<24: terms.append(ge(a,hi+1))
                out.add(tuple(sorted(terms)))
    return out

def run(seconds=245):
    end = monotonic()+seconds
    state = ROOT/"state.pkl"
    if state.exists():
        with state.open("rb") as f:
            idx, clauses, blocks, rounds, singles = pickle.load(f)
    else:
        idx, clauses, blocks, rounds, singles = 0,set(),set(),0,False
    def save():
        tmp = ROOT/"state.new"
        with tmp.open("wb") as f:
            pickle.dump((idx,clauses,blocks,rounds,singles),f,protocol=5)
        tmp.replace(state)
    base = [[-ge(a,h+1),ge(a,h)] for a in range(4) for h in range(1,24)]
    base += [[-ge(a,h),ge(a+1,h)] for a in range(3) for h in range(1,25)]
    with Minisat22(bootstrap_with=base) as s:
        for c in clauses: s.add_clause(c)
        for c in blocks: s.add_clause(c)
        seed = seedmodel()
        if idx == 0 and not rounds:
            R = adjacency(order(SEED),seed)
            chk = direct(R)
            sep = (sum(1 for _ in redcopies(R)),sum(1 for _ in bluecopies(R)))
            print("Twin seed: (four-sets, red, nine-sets, blue)",chk,
                  "separator counts",sep,flush=True)
            assert chk == (20475,0,6906900,12) and sep == (0,12)
        s.set_phases([v if v in seed else -v for v in V.values()])
        last = monotonic()
        while idx < len(GAPS):
            if monotonic() >= end:
                save()
                print("CHECKPOINT",idx,"placements refuted;",rounds,"models;",
                      len(clauses),"copy clauses;",len(blocks),"blocking cores",flush=True)
                return
            if idx and not singles:
                extra = single_clauses()
                for c in sorted(extra-clauses): s.add_clause(c)
                clauses.update(extra)
                singles = True
                print("Universal one-new-vertex clauses:",len(extra),flush=True)
            g = GAPS[idx]
            ass = assumptions(g)
            if not s.solve(assumptions=ass):
                core = s.get_core() or []
                c = tuple(sorted(-v for v in core))
                if c not in blocks:
                    blocks.add(c)
                    s.add_clause(c)
                idx += 1
                if idx == 1:
                    print("Doubled-class placement UNSAT;",rounds,
                          "models;",len(clauses),"copy clauses; gap core",core,flush=True)
                if not core:
                    idx = len(GAPS)
                if monotonic()-last > 35:
                    save()
                    print("Progress",idx,rounds,len(clauses),len(blocks),flush=True)
                    last = monotonic()
                continue
            model = {v for v in s.get_model() if 0 < v <= 102}
            ids = order(g)
            R = adjacency(ids,model)
            new = set()
            for red,gen in [(True,redcopies),(False,bluecopies)]:
                for p in islice(gen(R),512):
                    c = obstruction(ids,p,red)
                    assert c not in clauses
                    new.add(c)
            rounds += 1
            if not new:
                chk = direct(R)
                masks = " ".join(format(r >> (i+1),"x") for i,r in enumerate(R))
                print("SAT gaps",g,"1-based new positions",
                      [i+1 for i,v in enumerate(ids) if v>=24],
                      "row masks",masks,"independent counts",chk,flush=True)
                assert chk == (20475,0,6906900,0)
                (ROOT/"solution.txt").write_text(repr((g,masks,chk)))
                return
            for c in sorted(new): s.add_clause(c)
            clauses.update(new)
        save()
        print("EXHAUSTIVE UNSAT:",idx,"placements;",rounds,"separated models;",
              len(clauses),"copy clauses;",len(blocks),"blocking cores",flush=True)
        # Recheck globally without any assumption-core blocking clauses.
        with Minisat22(bootstrap_with=base) as fresh:
            for c in sorted(clauses): fresh.add_clause(c)
            if monotonic() < end-20:
                print("Fresh global solve, copy clauses only:",
                      "SAT" if fresh.solve() else "UNSAT",flush=True)

if __name__ == "__main__":
    run()
'''
script = work / "experiment.py"
script.write_text(src)
import runpy
runpy.run_path(str(script), run_name="__main__")
```
