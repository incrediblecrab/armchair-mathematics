```python
from itertools import combinations
from collections import Counter
import random, time
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

rng = random.Random(5701311)
FULL = 2047
# Row bit 0 is normalized to zero. Low/high halves of a bitmap refer
# to S and its complement, respectively, for the same 1024 partitions.
def normalize(w):
    return ((w ^ FULL) if w & 1 else w) >> 1

C = []
for d in range(1024):
    v = d << 1
    bits = bytearray(256)
    for s in range(2048):
        if (v & s) in (0, s):
            j = (s >> 1) if not s & 1 else 1024 + ((FULL ^ s) >> 1)
            bits[j >> 3] |= 1 << (j & 7)
    C.append(int.from_bytes(bits, "little"))

def extend(a, b, rows, x):
    for y in rows:
        t = C[y ^ x]
        b |= a & t
        a |= t
    return a, b

def state(rows):
    a = b = 0
    for i, x in enumerate(rows):
        a, b = extend(a, b, rows[:i], x)
    return a, b

def violations(b):
    return b & (b >> 1024)

def independently_check(rows):
    assert len(rows) == 13
    hist = Counter()
    for s in range(0, 2048, 2):
        def count(u):
            bins = Counter(min((x << 1) & u, (~(x << 1)) & u) for x in rows)
            return sum(n*(n-1)//2 for n in bins.values())
        cs, ct = count(s), count(FULL ^ s)
        hist[min(cs, ct)] += 1
    print("minimum side collision histogram:", sorted(hist.items()))
    assert max(hist) <= 1

def repair(seed, deadline):
    a, b = state(seed)
    if violations(b):
        return None, "invalid seed"
    allowed = [x for x in range(1024) if x not in seed
               and not violations(extend(a, b, seed, x)[1])]
    need = 13 - len(seed)
    if len(allowed) < need:
        return None, ("too few", len(allowed))
    cards = CardEnc.equals(range(1, len(allowed)+1), bound=need,
                           encoding=EncType.seqcounter)
    with Solver(name="g4", bootstrap_with=cards.clauses) as sat:
        calls = 0
        while time.monotonic() < deadline and calls < 700:
            if not sat.solve():
                return None, ("restricted UNSAT", len(allowed), calls)
            chosen = [i for i in sat.get_model() if 1 <= i <= len(allowed)]
            rows = seed + [allowed[i-1] for i in chosen]
            bad = violations(state(rows)[1])
            calls += 1
            if not bad:
                return rows, ("SAT", len(allowed), calls)
            # Learn conflicts from two actual colliding pairs on each side.
            learned = set()
            while bad:
                bit = bad & -bad
                s = 2*(bit.bit_length()-1)
                bad ^= bit
                supports = []
                for u in (s, FULL ^ s):
                    pairs = []
                    for i, j in combinations(range(13), 2):
                        if (((rows[i]^rows[j]) << 1) & u) in (0, u):
                            pairs.append(frozenset(chosen[t-len(seed)]
                                         for t in (i,j) if t >= len(seed)))
                    ps = min((p | q for p,q in combinations(pairs,2)), key=len)
                    supports.append(ps)
                conflict = tuple(sorted(supports[0] | supports[1]))
                assert conflict
                if conflict not in learned:
                    sat.add_clause([-i for i in conflict])
                    learned.add(conflict)
    return None, ("cutoff", len(allowed), calls)

def orbit(n, block, puncture=0):
    out = []
    for t in range(n):
        w = sum(1 << ((i+t) % n) for i in block)
        kept = [j for j in range(n) if not (puncture >> j) & 1]
        out.append(normalize(sum(((w>>j)&1) << i for i,j in enumerate(kept))))
    return out

paley = [0] + orbit(11, [1,3,4,5,9])
plane = orbit(13, [0,1,3,9], (1<<11)|(1<<12))
print("template defects:", [(len(r), violations(state(r)[1]).bit_count())
                            for r in (paley, plane)])
end = time.monotonic() + 220
stats = Counter()
witness = None
for size, trials in [(12,15),(11,50),(10,100),(9,130),(8,180),(7,180)]:
    seen = set()
    for t in range(trials):
        template = (paley, plane)[t % 2]
        seed = tuple(sorted(rng.sample(template,size)))
        if seed in seen:
            continue
        seen.add(seed)
        witness, result = repair(list(seed), min(end,time.monotonic()+1.5))
        stats[(size, result if isinstance(result,str) else result[0])] += 1
        if witness or time.monotonic() >= end:
            break
    if witness or time.monotonic() >= end:
        break
print("seeded SAT statistics:", sorted(stats.items()))
if witness:
    print("SAT rows (11-bit words, bit 0 is column 1):", [x<<1 for x in witness])
    independently_check(witness)
else:
    print("No witness in these restricted searches; no tier exclusion.")
```
