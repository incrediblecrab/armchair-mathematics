```python
from pathlib import Path
import sys, time, random
root = Path("k4-profile-audit-hcq24wiv").resolve()
assert (root / "keys.bin").is_file()
sys.path.insert(0, str(root))

(root / "synth.py").write_text(r'''
from functools import lru_cache
from itertools import combinations
from pysat.solvers import Solver
from profiles import KEY, END, domains, lattice

@lru_cache(maxsize=16384)
def members(p):
    return tuple(i for i in range(16) if p >> i & 1)

def gaps_of(c,t):
    d = domains(c)
    gaps = [(END,)]
    for i in reversed(range(8)):
        gaps.append(lattice(tuple(sorted({p & d[i] for p in gaps[-1]} | {t[i]}))))
    return gaps[::-1]

@lru_cache(maxsize=256)
def constants(c):
    d = domains(c)
    suffix = [0]*9
    for i in reversed(range(8)):
        suffix[i] = suffix[i+1] | (1 << c[i])
    live = [sum(1 << h for h in range(16) if h | s == 15) for s in suffix]
    subset = [sum(1 << y for y in range(16) if h & ~y == 0) for h in range(16)]
    return d,live,subset

class Model:
    def __init__(self, raw):
        u = KEY.unpack(raw)
        c,t = u[:8],u[8:]
        d,live,subset = constants(c)
        self.c,self.t,self.live,self.subset = c,t,live,subset
        self.nodes = []
        self.start = None
        # (pre-gap, post-gap, added color bit, entry, post domain, winning post predicate)
        for g,ps in enumerate(gaps_of(c,t)):
            for p in ps:
                if g == 0 and p & 1:
                    self.start = len(self.nodes)
                self.nodes.append((g,g,0,p,d[g],p))
            if g < 8:
                b = 1 << c[g]
                image = lambda p: sum(1 << h for h in {a | b for a in members(p)})
                self.nodes.append((g,g+1,b,t[g],image(d[g]),image(t[g])))
        self.can = [w & live[g] for _,g,_,_,_,w in self.nodes]
        self.req = []
        for v,(_,g,_,_,domain,w) in enumerate(self.nodes):
            rows = {x:[] for x in members(self.can[v])}
            for z,(j,k,b,e,_,_) in enumerate(self.nodes):
                if j < g or v == z:
                    continue
                # On this domain: W is a union or intersection of its entries.
                e0 = e & domain
                if (w & ~e0) and (e0 & ~w):
                    continue
                for x in members(self.can[v] & e0):
                    h = x | b
                    assert h < 15
                    if live[k] >> h & 1:
                        rows[x].append((z,h))
            self.req.append(rows)

    def domination(self):
        # row[h] has bit y if every abstract continuation authorized from
        # virtual mask y is safe to simulate from h. Test all later colored
        # entries recursively; uncolored predicates are positive expressions
        # in those entries and END.
        a = [None]*9
        for g in reversed(range(9)):
            row = []
            for h in range(16):
                p = 0
                for y in range(16):
                    if h == 15 and y != 15:
                        continue
                    if (self.live[g] >> h & 1) and not (self.live[g] >> y & 1):
                        continue
                    for j in range(g,8):
                        if self.t[j] >> y & 1:
                            b = 1 << self.c[j]
                            if not (self.t[j] >> h & 1 and a[j+1][h|b] >> (y|b) & 1):
                                break
                    else:
                        p |= 1 << y
                row.append(p)
            a[g] = row
        return a

    def solve(self, mode):
        if self.start is None:
            return [ (15,15) for _ in self.nodes ],0
        ordinary = mode == "ordinary"
        rel = self.domination() if mode == "dom" else [self.subset]*9
        seq = 0
        def var():
            nonlocal seq
            seq += 1
            return seq
        clauses = []
        f = [[var(),var()] for _ in range(8)] if ordinary else []
        ids = [[{x:var() for x in members(p)} for q in range(2 if ordinary else 1)]
               for p in self.can]
        for slots in ids:
            for slot in slots:
                vs = list(slot.values())
                if ordinary:
                    clauses.extend([-a,-b] for a,b in combinations(vs,2))
                elif len(vs) <= 7:
                    clauses.extend([-a,-b,-c] for a,b,c in combinations(vs,3))
                else:
                    # At most two: unary thresholds on successive prefixes.
                    one,two = 0,0
                    for v in vs:
                        i,j = var(),var()
                        clauses.append([-v,i])
                        if one:
                            clauses.extend(([-one,i],[-two,j],[-one,-v,j],[-two,-v]))
                        one,two = i,j
        clauses.append([ids[self.start][0][0]])
        options = {}
        def opts(z,h,q):
            key = z,h,q
            if key not in options:
                p = rel[self.nodes[z][1]][h] & self.can[z]
                options[key] = [ids[z][q][y] for y in members(p)]
            return options[key]
        for v,rows in enumerate(self.req):
            for x,edges in rows.items():
                for q,slot in enumerate(ids[v]):
                    neg = -slot[x]
                    for z,h in edges:
                        j,_,b,_,_,_ = self.nodes[z]
                        if ordinary and b:
                            flag = f[j][q]
                            clauses.append([neg,flag] + opts(z,h,0))
                            clauses.append([neg,-flag] + opts(z,h,1))
                        else:
                            clauses.append([neg] + opts(z,h,q))
        with Solver(name="g4", bootstrap_with=clauses) as solver:
            if not solver.solve():
                return None
            on = {v for v in solver.get_model() if v > 0}
        reps = []
        for slots in ids:
            if ordinary:
                reps.append(tuple(next((x for x,v in slot.items() if v in on),15) for slot in slots))
            else:
                xs = [x for x,v in slots[0].items() if v in on]
                # The start has just the one candidate, so q0 is always zero.
                reps.append(tuple((xs+[15,15])[:2]))
        flags = sum(1 << (2*i+q) for i in range(len(f)) for q in range(2) if f[i][q] in on)
        return reps,flags
''', encoding="ascii")

import synth
from collections import Counter
data = (root / "keys.bin").read_bytes()
N = len(data)//24
indices = sorted(random.Random(41026).sample(range(N), 240))
counts = Counter()
work = Counter()
first_unsolved = None
start = time.monotonic()
for i in indices:
    ts = time.monotonic()
    m = synth.Model(data[24*i:24*(i+1)])
    work["graph"] += time.monotonic()-ts
    for mode in ("ordinary","edges","dom"):
        ts = time.monotonic()
        result = m.solve(mode)
        work[mode] += time.monotonic()-ts
        if result is not None:
            counts[mode] += 1
            break
    else:
        counts["no_rep_certificate"] += 1
        if first_unsolved is None:
            first_unsolved = (i,m.c,m.t)
print("Calibration on 240 reproducibly sampled keys:", dict(counts))
print("Seconds by stage:", {k:round(v,3) for k,v in work.items()})
print("First key lacking these sufficient certificates:", first_unsolved)
```
