```python
from itertools import permutations
from functools import cache
from collections import Counter

# Test the same group signature with the switch-count limit removed.
# Between colored visits, OR (Adam) and AND (Eve) compute a monotone
# function of the later colored exits and the sink. Conversely every
# nonconstant monotone function is realizable by an uncolored DNF gadget.
H = (5, 9, 6, 10)
pos = (1, 2, 4, 8, 6, 10, 12)
neg = (3, 5, 9, 14)
U = (1 << 256) - 1

@cache
def dnfs(n):
    terms = [()]
    for m in range(1, 1 << n):
        terms += [a + (m,) for a in terms if all((s & m) != s for s in a)]
    return terms[1:]  # nonempty antichains of nonempty terms

assert [len(dnfs(n)) for n in range(1, 5)] == [1, 4, 18, 166]

# Bit 16*T+B says one policy is safe for every prefix in group B
# when the already-visited suffix colors have mask T.
sink = sum(1 << (16*T+B) for T in range(16) for B in range(1, 16)
           if all((T | h) != 15 for r, h in enumerate(H) if B & (1 << r)))
hi = {c: sum(0xffff << (16*T) for T in range(16) if T & c)
      for c in (1, 2, 4, 8)}

def run(p):
    totals = Counter()
    witness = None

    def rec(i, kids, programs):
        nonlocal witness
        if i >= 0:
            meets = [U]
            for m in range(1, 1 << len(kids)):
                l = m & -m
                meets.append(meets[m-l] & kids[l.bit_length()-1])
            c = 1 << (p[i]-1)
            for d in dnfs(len(kids)):
                z = 0
                for m in d:
                    z |= meets[m]
                z &= hi[c]
                v = z | (z >> (16*c))  # input slice T reads output slice T|c
                rec(i-1, (v,) + kids, (d,) + programs)
            return

        totals["tuples"] += 1
        full = (1 << len(kids)) - 1
        inputs = {B: sum(1 << j for j, v in enumerate(kids) if v & (1 << B))
                  for B in pos + neg}
        ones = [(inputs[B], B) for B in pos] + [(full, 0)]
        zeros = [(inputs[B], B) for B in neg] + [(0, 0)]
        # A monotone root fits iff no required 1 lies below a required 0.
        repair = None
        for a, P in ones:
            for b, N in zeros:
                if a & ~b == 0:
                    ends = {P, N} - {0}
                    repair = ends if repair is None else repair & ends
                    if not repair:
                        return
        if repair is not None:
            for B in repair:
                totals[B] += 1
            return
        totals["fits"] += 1
        if witness is None:
            on = {m for m, _ in ones}
            root = tuple(sorted(m for m in on if not any(t != m and t & m == t for t in on)))
            witness = (root,) + programs

    rec(3, (sink,), ())
    assert totals["tuples"] == 11952
    return totals, witness

def check(p, programs):
    names = ("x",) + tuple("b%d" % c for c in p) + ("sink",)
    for i, d in enumerate(programs):
        print(names[i], "Adam chooses one term; Eve chooses one exit in it:",
              [[names[j] for j in range(i+1, 6) if m & (1 << (j-i-1))] for m in d])
    @cache
    def losses(i, T):
        if i == 5:
            return {sum(1 << r for r, h in enumerate(H) if T | h == 15)}
        if i:
            T |= 1 << (p[i-1]-1)
        result = set()
        for m in programs[i]:
            possible = {0}
            for j in range(i+1, 6):
                if m & (1 << (j-i-1)):
                    possible = {a | b for a in possible for b in losses(j, T)}
            result.update(possible)
        return result
    L = sorted(losses(0, 0))
    good = [B for B in range(1, 16) if any(B & l == 0 for l in L)]
    assert all(B in good for B in pos) and all(B not in good for B in neg)
    print("exact attainable loss bitsets", L, "safe groups", good, flush=True)

all_counts = Counter()
first = None
for p in permutations((1, 2, 3, 4)):
    if p.index(1) > p.index(3):
        continue
    counts, witness = run(p)
    all_counts.update(counts)
    print("order", p, "tuples", counts["tuples"], "exact fits", counts["fits"], flush=True)
    if witness is not None and first is None:
        first = (p, witness)
        check(*first)
print("totals", dict(all_counts))
print("integer keys count otherwise-infeasible tuples repaired by dropping that one group requirement")
```
