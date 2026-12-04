```python
from collections import Counter, defaultdict
from fractions import Fraction
from functools import cache, lru_cache
from math import lcm
from random import Random

import numpy as np
from scipy.optimize import linprog

# Positive control for the same selected windows: can a single fixed utility
# profile realize even the outward braid, starting from truth?
@lru_cache(4096)
def swaps(r):
    return tuple(r[:k] + (r[k+1], r[k]) + r[k+2:] for k in range(len(r)-1))

def move(p, i, k):
    q = swaps(p[i])[k]
    return (p[0], q) if i else (q, p[1])

@lru_cache(32768)
def rr(p):
    m = len(p[0])
    t = [0, 0]
    used = first = 0
    for j in range(m):
        i = j % 2
        while used & (1 << p[i][t[i]]):
            t[i] += 1
        bit = 1 << p[i][t[i]]
        used |= bit
        if not i:
            first |= bit
    return first

@lru_cache(8192)
def solve(n, constraints):
    # Cw >= b includes the gap lower bounds. Floating LP only proposes
    # certificates; neither feasibility nor infeasibility is accepted on status.
    rows = {tuple(int(j == k) for j in range(n)): 1 for k in range(n)}
    for d, b in constraints:
        rows[d] = max(rows.get(d, 0), b)
    C, b = tuple(rows), tuple(rows.values())
    if all(sum(row) >= h for row, h in zip(C, b)):
        return (1,) * n
    M, rhs = np.array(C, dtype=float), np.array(b, dtype=float)
    sol = linprog(np.ones(n), A_ub=-M, b_ub=-rhs,
                  bounds=(None, None), method="highs")
    def integers(x):
        f = [Fraction(float(t)).limit_denominator(10**6) for t in x]
        den = lcm(*(v.denominator for v in f))
        return tuple(int(den*v) for v in f)
    if sol.success:
        w = integers(sol.x)
        assert all(sum(x*y for x,y in zip(row,w)) >= h for row,h in zip(C,b))
        return w
    assert sol.status == 2, sol.message
    dual = linprog(np.zeros(len(C)), A_eq=np.vstack((M.T,rhs)),
                   b_eq=[0]*n+[1], bounds=(0,None), method="highs")
    assert dual.success, dual.message
    y = integers(dual.x)
    assert min(y) >= 0 and sum(x*h for x,h in zip(y,b)) > 0
    assert all(sum(x*row[j] for x,row in zip(y,C)) == 0 for j in range(n))
    return None

def run(m):
    ident = tuple(range(m))
    rng = Random(315000+m)
    sample = []
    while len(sample) < 128:
        b = tuple(rng.sample(ident,m))
        if b not in sample:
            sample.append(b)
    stats, witness = Counter(), None
    full = (1 << m)-1
    for trial,b in enumerate(sample):
        truth = (ident,b)
        tops = [[sum(1 << x for x in r[:h]) for h in range(1,m)] for r in truth]
        @cache
        def counts(i,z):
            own = full ^ z if i else z
            return tuple((own & h).bit_count() for h in tops[i])
        @cache
        def gain_possible(i,z,old):
            return any(a>b for a,b in zip(counts(i,z),counts(i,old)))
        @cache
        def alts(p,i):
            return tuple(rr(move(p,i,k)) for k in range(m-1))
        @cache
        def active(p,i):
            return tuple(k for k,z in enumerate(alts(p,i)) if gain_possible(i,z,rr(p)))
        @cache
        def undominated(p,i,k):
            z = alts(p,i)[k]
            return all(y == z or gain_possible(i,z,y) for y in (rr(p), *alts(p,i)))
        @cache
        def rows(p,i,k):
            z = counts(i,alts(p,i)[k])
            return frozenset((tuple(x-y for x,y in zip(z,counts(i,alt))), strict)
                for alt,strict in [(rr(p),1)] + [(v,0) for v in alts(p,i)])
        paths = defaultdict(list)
        paths[truth].append(())
        frontier = [(truth,())]
        for _ in range(2):
            nxt = []
            for p,path in frontier:
                for i in (0,1):
                    for k in active(p,i):
                        q,seq = move(p,i,k), path+((i,k),)
                        paths[q].append(seq)
                        nxt.append((q,seq))
            frontier = nxt

        candidates = []
        for p in paths:
            windows = [[set(r[s:s+4]) for s in range(m-3)] for r in p]
            n = [[sum(s <= k < s+3 for k in active(p,i)) for s in range(m-3)]
                 for i in (0,1)]
            for s,U in enumerate(windows[0]):
                for t,V in enumerate(windows[1]):
                    h = len(U & V)
                    if h in (2,3):
                        x,y = n[0][s],n[1][t]
                        candidates.append((p,s,t,h,min(x,y),x+y))

        selected = set()
        for slot in range(4):
            c = max((c for c in candidates if c[0] not in selected), default=None,
                    key=lambda c:(int(c[4]>0),c[4],c[5],int(c[3]==3-slot%2),
                                  len(paths[c[0]][0]),-c[1]-c[2],-c[1],-c[2]))
            if c is None:
                break
            entry,s,t,overlap,_,_ = c
            selected.add(entry)
            stats["windows"] += 1
            geometric = feasible = False

            # Stop a branch at its first completed braid. If a later braid on
            # that branch is feasible, this first one is feasible as well.
            todo = [(entry,(),(entry,))]
            while todo:
                p,tail,seen = todo.pop()
                for i,start in enumerate((s,t)):
                    for k in active(p,i):
                        if not (start <= k < start+3 and undominated(p,i,k)):
                            continue
                        q = move(p,i,k)
                        assert q not in seen
                        ext = tail+((i,k),)
                        word = [j for a,j in ext if a==i]
                        if not (len(word)>=3 and word[-3]==word[-1]
                                and abs(word[-2]-word[-1])==1):
                            todo.append((q,ext,seen+(q,)))
                            continue
                        geometric = True
                        for prefix in paths[entry]:
                            route = prefix+ext
                            cons = [set(),set()]
                            u = truth
                            for a,j in route:
                                cons[a].update(rows(u,a,j))
                                u = move(u,a,j)
                            assert u == q
                            W = [solve(m-1,frozenset(r)) for r in cons]
                            stats["prefix_plus_braid_paths_tested"] += 1
                            if None in W:
                                continue
                            feasible = True
                            stats["exactly_feasible_paths"] += 1
                            if witness is not None and len(route)>=witness["length"]:
                                continue
                            values = [[0]*m for _ in range(2)]
                            for a in range(2):
                                for j in reversed(range(m-1)):
                                    r = truth[a]
                                    values[a][r[j]] = values[a][r[j+1]] + W[a][j]
                            def value(a,z):
                                own = full^z if a else z
                                return sum(values[a][x] for x in ident if own & (1<<x))
                            replay, u = [], truth
                            for a,j in route:
                                opts = tuple(value(a,z) for z in alts(u,a))
                                old, new = value(a,rr(u)), opts[j]
                                assert new == max(opts) and new > old
                                replay.append((old,new,tuple(k for k,v in enumerate(opts) if v==new)))
                                u = move(u,a,j)
                            witness = dict(length=len(route),trial=trial,truth=truth,
                                window_starts=(s,t),prefix_length=len(prefix),
                                moves=route,utilities_by_label=values,
                                stay_best_all_best_cuts=replay)
            stats["windows_with_projected_braid"] += geometric
            stats["windows_with_exact_IRR_braid"] += feasible
    assert (stats["windows"],stats["windows_with_projected_braid"]) == (
        (323,11) if m==12 else (296,7))
    print("m",m,dict(stats))
    print("Shortest exact outward braid; all indices zero-based:",witness,flush=True)

for m in (12,14):
    run(m)
```
