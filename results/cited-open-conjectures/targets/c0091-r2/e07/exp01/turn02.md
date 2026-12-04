```python
import sys, pickle, time
from pathlib import Path
from itertools import product
from functools import lru_cache

work = Path("/tmp/twoport-9a61sd84")
sys.path.insert(0, str(work))
from twoport import Cut, cut_orbits, seed_sig, CLOSE

with (work / "bases.pkl").open("rb") as f:
    bases = pickle.load(f)

words = {k: list(product(range(7), repeat=k)) for k in (2, 3)}
restore = CLOSE.bit_length() - 1
t0 = time.monotonic()

def tables(n, E, cut):
    c = Cut(n, E, cut)
    k = len(cut)
    f = u = 0
    with c.solver(True) as s4, c.solver(False) as su:
        for i, word in enumerate(words[k]):
            a = tuple(lit for block, j in zip(c.st, word) for lit in block[j])
            if s4.solve(assumptions=a):
                f |= 1 << i
                u |= 1 << i
            elif su.solve(assumptions=a):
                u |= 1 << i
    return f, u

@lru_cache(None)
def seed(n, E, e):
    return seed_sig(n, E, e)

def check_marginals(n, E, cut, f, u):
    k = len(cut)
    for r, e in enumerate(cut):
        pos = [sum((j if s == r else restore) * 7**(k-1-s) for s in range(k))
               for j in range(7)]
        got = tuple(sum(((m >> z) & 1) << j for j, z in enumerate(pos))
                    for m in (f, u))
        assert got == seed(n, E, e), (n, cut, r, got, seed(n, E, e))

# A table contains the exact joint boundary relation, not the product of its marginals.
# All root choices will be applied to each table; endpoint reversals are handled by REV.
for n in (4, 6, 8, 10):
    for g, E in enumerate(bases[n]):
        path = work / f"tables-{n}-{g}.pkl"
        if path.exists():
            continue
        rows = []
        for k in (2, 3):
            weight = 0
            for cut, mult in cut_orbits(n, E, k):
                f, u = tables(n, E, cut)
                check_marginals(n, E, cut, f, u)
                rows.append((cut, mult, f, u))
                weight += mult
            from math import comb
            assert weight == comb(len(E), k)
        with path.open("wb") as fd:
            pickle.dump(rows, fd)
        print("BASE", n, g, "cut orbits", len(rows), "elapsed",
              round(time.monotonic()-t0, 1), flush=True)
        if time.monotonic()-t0 > 240:
            print("CHECKPOINT: remaining bases can resume from these files", flush=True)
            raise SystemExit

for k in (2, 3):
    orbits = placements = four_states = unrestricted_states = different = 0
    for n in (4, 6, 8, 10):
        for g in range(len(bases[n])):
            with (work / f"tables-{n}-{g}.pkl").open("rb") as fd:
                rows = pickle.load(fd)
            for cut, mult, f, u in rows:
                if len(cut) != k:
                    continue
                orbits += 1
                placements += mult
                four_states += f.bit_count()
                unrestricted_states += u.bit_count()
                different += f != u
    print("CUTS", k, "orbits", orbits, "unordered placements", placements,
          "joint states on representatives (four, unrestricted)", four_states,
          unrestricted_states, "different relations", different)
print("ALL_TEMPLATE_TABLES_COMPLETE", flush=True)
```
