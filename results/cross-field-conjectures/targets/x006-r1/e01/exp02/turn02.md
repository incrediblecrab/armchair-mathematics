```python
import itertools
import random
import time
from functools import lru_cache

import numpy as np
from pysat.card import CardEnc, EncType
from pysat.solvers import Minisat22

# Try to rule out the proposed obstruction for entire classes of placements.
# q_i is the number of small entries before row i's first dominant endpoint.
# A sufficient certificate is: pass every prefix through q_i and never own
# a negative dominant endpoint without also owning its positive mate.
# While a pair is open, its signed slack is at least B before outside terms.
# After closure a non-trapped row has slack at least 3B before outside terms.
# Outside terms cost at most 24 at scale 32, or 152 at scale 1024.
start = time.monotonic()
rng = random.Random(261123783)
small = (-2, -1, 1, 2)
masks = np.arange(1024)
h = np.arange(3**10)
owners = [sum((1 << j) * ((h // 3**j) % 3 == i) for j in range(10))
          for i in range(3)]

def early_profile(row):
    own = [0]
    repair = [0]
    passed = [True]
    total = 0
    for v in row:
        total += v
        own = own + [x + v for x in own]
        repair = [max(x, v) for x in repair] + [max(x, -v) for x in repair]
        passed = [p and 3*(x+r) >= total
                  for p, x, r in zip(passed*2, own, repair)]
    return sum(int(p) << j for j, p in enumerate(passed))

data = {}
for q in range(7):
    representatives = {}
    for row in itertools.product(small, repeat=q):
        representatives.setdefault(early_profile(row), row)
    # A row with fewer admissible ownership masks is harder. Checking all
    # inclusion-minimal profiles therefore covers every actual small prefix.
    minimal = []
    for p in sorted(representatives, key=int.bit_count):
        if not any((k & p) == k for k in minimal):
            minimal.append(p)
    rows = [representatives[p] for p in minimal]
    E = np.array([[(p >> j) & 1 for j in range(1 << q)] for p in minimal],
                 dtype=bool)
    L = []
    for b, c, d in itertools.combinations(range(q+1, 10), 3):
        for p, n in [(q,b), (b,q)]:
            for P, N in [(c,d), (d,c)]:
                L.append((p,n,P,N))
    A = np.array([~((((masks >> n) & ~(masks >> p)) |
                     ((masks >> N) & ~(masks >> P))) & 1).astype(bool)
                  for p,n,P,N in L])
    data[q] = rows, E, L, A
    print("q, distinct early profiles, minimal profiles, layouts:",
          q, len(representatives), len(rows), len(L), flush=True)

class ClassSearch:
    def __init__(self, qs):
        self.qs = qs
        self.s = Minisat22()
        self.top = 0
        self.groups = []
        self.failure_vars = {}
        self.clauses = set()
        self.rank = np.ones(3**10)
        for i, q in enumerate(qs):
            rows, E, L, A = data[q]
            ev = self.onehot(len(rows))
            lv = self.onehot(len(L))
            self.groups.append((ev, lv))
            self.rank *= (E.mean(axis=0)[owners[i] % (1 << q)] *
                          A.mean(axis=0)[owners[i]])
        self.iterations = 0

    def onehot(self, size):
        xs = list(range(self.top+1, self.top+size+1))
        self.top += size
        self.s.add_clause(xs)
        if size > 1:
            cnf = CardEnc.atmost(xs, bound=1, top_id=self.top,
                                 encoding=EncType.seqcounter)
            self.top = cnf.nv
            self.s.append_formula(cnf.clauses)
        return xs

    def failvar(self, i, kind, mask):
        q = self.qs[i]
        if kind == 0:
            mask %= 1 << q
        key = (i, kind, mask)
        if key not in self.failure_vars:
            T = data[q][1 if kind == 0 else 3]
            opts = self.groups[i][kind]
            bad = [opts[j] for j in np.flatnonzero(~T[:,mask])]
            if len(bad) == 1:
                lit = bad[0]
            elif bad:
                self.top += 1
                lit = self.top
                self.s.add_clause([-lit] + bad)
            else:
                lit = 0
            self.failure_vars[key] = lit
        return self.failure_vars[key]

    def exclude_witness(self, a):
        # An adversarial triple must reject this specific fair recipient map.
        clause = tuple(v for i in range(3) for kind in range(2)
                       if (v := self.failvar(i, kind, int(owners[i][a]))))
        if clause not in self.clauses:
            self.s.add_clause(list(clause))
            self.clauses.add(clause)

    def solve(self, budget):
        until = time.monotonic() + budget
        while time.monotonic() < until:
            self.s.conf_budget(1800)
            sat = self.s.solve_limited()
            if sat is False:
                return "proved", None
            if sat is None:
                continue
            self.iterations += 1
            model = set(self.s.get_model())
            live = np.ones(3**10, dtype=bool)
            description = []
            for i, q in enumerate(self.qs):
                rows, E, L, A = data[q]
                e, l = [next(j for j, x in enumerate(group) if x in model)
                        for group in self.groups[i]]
                live &= E[e, owners[i] % (1 << q)] & A[l, owners[i]]
                description.append((rows[e], L[l]))
            ids = np.flatnonzero(live)
            if not len(ids):
                return "stronger-certificate obstruction", description
            if len(ids) <= 48:
                batch = ids
            else:
                # Broad-coverage schedules plus diverse ones. Ranking does not
                # enter the integer feasibility predicate or the UNSAT result.
                sampled = rng.sample(range(len(ids)), min(1024, len(ids)))
                pool = ids[sampled]
                batch = list(pool[np.argsort(self.rank[pool])[-20:]])
                batch += list(pool[:28])
            for a in batch:
                self.exclude_witness(a)
        return "unresolved", None

classes = list(itertools.combinations_with_replacement(range(7), 3))
proved, unresolved, obs = [], [], []
for qs in classes:
    if time.monotonic()-start > 258:
        break
    test = ClassSearch(qs)
    result, desc = test.solve(2.6)
    if result == "proved":
        proved.append(qs)
    elif result == "unresolved":
        unresolved.append(qs)
    else:
        obs.append((qs, desc))
        print(result, qs, desc, flush=True)
    test.s.delete()
    if len(proved)+len(unresolved)+len(obs) in (20, 40, 60, 84):
        print("progress proved/unresolved/obstruction", len(proved),
              len(unresolved), len(obs), flush=True)
print("PROVED", proved)
print("UNRESOLVED", unresolved)
print("OBSTRUCTIONS", obs[:12])
print("UNTESTED", classes[len(proved)+len(unresolved)+len(obs):])
print("elapsed", round(time.monotonic()-start, 2))
```
