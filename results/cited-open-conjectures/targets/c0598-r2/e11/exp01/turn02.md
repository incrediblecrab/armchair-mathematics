```python
from itertools import combinations
from collections import Counter
import numpy as np
from pysat.card import CardEnc
from pysat.formula import IDPool
from pysat.solvers import Solver

REPS = [853036, 853037, 1051774, 1180788, 1180922, 1573950]
F = (1 << 15) - 1

def bits(s):
    while s:
        b = s & -s
        yield b.bit_length() - 1
        s ^= b

def residual(m):
    A = [0] * 15
    for u, v in combinations(range(15), 2):
        i, x = divmod(u, 5)
        j, y = divmod(v, 5)
        d = (y-x) % 5
        if i == j:
            pos = 15 + 2*i + min(d, 5-d) - 1
        else:
            pos = {(0,1):0, (0,2):5, (1,2):10}[i,j] + d
        if m >> pos & 1:
            A[u] |= 1 << v
            A[v] |= 1 << u
    return A

def paths(A, length):
    def extend(path, available):
        if len(path) == length:
            yield path
            return
        u = path[-1]
        left = available & ~(A[u] | (1 << u))
        for v in bits(A[u] & available):
            yield from extend(path + (v,), left)
    for u in range(len(A)):
        yield from extend((u,), ((1 << len(A))-1) ^ (1 << u))

def shift(t, j):
    return sum(1 << (5*(u//5) + (u+j)%5) for u in bits(t))

def add_entrance(H, t):
    # 15 is the entrance and 16 is the stationary guard's root.
    return [s | (((t >> u) & 1) << 15) for u,s in enumerate(H)] + [
        t | (1 << 16), 1 << 15]

def game_table(H):
    grow = np.zeros(1 << 15, dtype=np.int32)
    for u,s in enumerate(H):
        b = 1 << u
        grow[b:2*b] = grow[:b] | s | b
    return grow

def resists(A, grow):
    closed = np.array([s | (1 << u) for u,s in enumerate(A)], dtype=np.int32)
    nb = [list(bits(int(s))) for s in closed]
    width = max(map(len,nb))
    ix = np.array([ns + [ns[0]]*(width-len(ns)) for ns in nb])
    W = F & ~(closed[:,None] | closed[None,:])
    while W.min() != 0:
        reply = grow[W]
        step1 = np.bitwise_and.reduce(reply[ix,:], axis=1)
        step2 = np.bitwise_and.reduce(step1.T[ix,:], axis=1).T
        new = W & step2
        if np.array_equal(new, W):
            return True
        W = new
    return False

def packing(caps, footprints):
    # Before any entrance-pair edges are added, compute the exact packing
    # number truncated at seven. Unary copies of a footprint permit repeats.
    if not footprints:
        return 0, [], None
    pool = IDPool()
    by_vertex = [[] for _ in caps]
    choices = []
    clauses = []
    for t in sorted(footprints):
        previous = None
        for j in range(min(7, *(caps[u] for u in bits(t)))):
            v = pool.id((t,j))
            if previous is not None:
                clauses.append([-v, previous])
            previous = v
            choices.append((v,t))
            for u in bits(t):
                by_vertex[u].append(v)
    for xs,k in zip(by_vertex,caps):
        if len(xs) > k:
            clauses.extend(CardEnc.atmost(xs, bound=k, vpool=pool).clauses)
    minsize = min(t.bit_count() for t in footprints)
    upper = min(7, sum(caps)//minsize, len(choices))
    for k in range(upper, 0, -1):
        need = CardEnc.equals([v for v,_ in choices], bound=k, vpool=pool)
        with Solver(name='g4', bootstrap_with=clauses+need.clauses) as sol:
            if sol.solve():
                positive = set(x for x in sol.get_model() if x > 0)
                picked = [t for v,t in choices if v in positive]
                assert len(picked) == k
                assert all(sum((t >> u) & 1 for t in picked) <= cap
                           for u,cap in enumerate(caps))
                return k, picked, upper
    return 0, [], upper

all_t = np.array([t for t in range(1,F+1) if t.bit_count() <= 6], dtype=np.int32)
stage = Counter()
for m in REPS:
    H = residual(m)
    caps = [7-s.bit_count() for s in H]
    grow = game_table(H)
    assert min(caps) >= 0 and resists(H,grow) and next(paths(H,6), None) is None
    saturated = sum(1 << u for u,c in enumerate(caps) if not c)
    ok = (all_t & saturated) == 0
    constraints = {(1 << p[0], sum(1 << u for u in p)) for p in paths(H,4)}
    for endpoint,support in constraints:
        ok &= (all_t & support) != endpoint
    ts = set(map(int,all_t[ok]))
    one = set()
    final = set()
    final_reps = []
    todo = ts.copy()
    while todo:
        t = min(todo)
        orb = {shift(t,j) for j in range(5)}
        assert orb <= todo
        todo -= orb
        A = add_entrance(H,t)
        if resists(A, grow):
            one.update(orb)
            if next(paths(A,6), None) is None:
                final.update(orb)
                final_reps.append(t)
    k, witness, upper = packing(caps,final)
    stage['endpoint'] += bool(ts)
    stage['one-entrance resistant'] += bool(one)
    stage['also P6-free on H+z+g'] += bool(final)
    stage['degree-feasible seven'] += (k == 7)
    print("mask", m, "capacity", sum(caps), "endpoint-compatible",len(ts),
          "one-entrance resistant",len(one), "also P6-free",len(final),
          "sizes",dict(sorted(Counter(t.bit_count() for t in final).items())),
          "packing upper bound",upper,"exact packing up to seven",k,
          "packing witness",witness, flush=True)
    print("fully surviving footprint representatives under translation:",final_reps,flush=True)
print("residual isomorphism class counts:",dict(stage))
```
