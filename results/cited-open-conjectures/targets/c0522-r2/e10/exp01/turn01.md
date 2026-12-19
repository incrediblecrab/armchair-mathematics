```python
from collections import Counter
from functools import cache
from itertools import combinations_with_replacement
from math import comb

# X=A0..A2,D0..D8; Y=C0..C2,B0..B8. Both induce K12 in G.
L = (1 << 12) - 1
V = (1 << 24) - 1

def bits(indices):
    return sum(1 << i for i in indices)

def rotate(p, r):
    low = p & 7
    return (p & 24) | (((low << r) | (low >> (3-r))) & 7)

def orbit(p):
    return {rotate(p, r) for r in range(3)}

reps = [p for p in range(32) if p == min(orbit(p))]
small = [p for p in reps if p.bit_count() <= 2]

def cross_rows(params):
    rows = [7]*3 + [0]*9
    for b in range(9):
        t, r = divmod(b, 3)
        forbidden = (15 if t < 2 else 0) | (rotate(params[t], r) << 4)
        for d in range(9):
            if not (forbidden >> d) & 1:
                rows[3+d] |= 1 << (3+b)
    return rows

def adjacency(rows):
    cols = [bits(i for i, row in enumerate(rows) if (row >> j) & 1)
            for j in range(12)]
    return ([(L ^ (1 << i)) | (row << 12) for i, row in enumerate(rows)] +
            [col | ((L ^ (1 << j)) << 12) for j, col in enumerate(cols)])

def matching_counter(adj):
    @cache
    def P(s):
        if not s:
            return 1
        v = s & -s
        rest = s ^ v
        neighbors = adj[v.bit_length()-1] & rest
        total = 0
        while neighbors:
            w = neighbors & -neighbors
            neighbors ^= w
            total += P(rest ^ w)
        return total
    return P

def choose(n, k):
    return comb(n, k) if 0 <= k <= n else 0

def count_failed_halves(rows):
    # U = S intersect X; W = Y minus S, so |U|=|W|=m.
    # Even splits match internally. For odd m, S is bad iff N(U) <= W;
    # then its complement is good iff W meets N(X minus U).
    N = [0]*4096
    failures = 0
    for u in range(1, 4096):
        v = u & -u
        N[u] = N[u ^ v] | rows[v.bit_length()-1]
    for u in range(1, 4096):
        m = u.bit_count()
        if not m % 2:
            continue
        need, outside = N[u], N[L ^ u]
        q = need.bit_count()
        bad = choose(12-q, m-q)
        both_bad = (0 if need & outside else
                    choose(12-q-outside.bit_count(), m-q))
        failures += bad - both_bad
    return failures

# The planted A0-C0 witness, and a 13-set giving six different
# candidate obstructions to extendability by leaving out one B vertex.
ac = (1 << 0) | (1 << 12)
plant = ac | bits(range(3, 7)) | bits(range(15, 21))
pool = bits(range(7)) | bits(range(15, 21))

raw = admissible = labeled = extendable = 0
failure_hist = Counter()
complement_counts = []
plant_complement_counts = []
for p, q in combinations_with_replacement(small, 2):
    for r in reps:
        params = (p, q, r)
        weight = (1 + (p != q)) * len(orbit(p))*len(orbit(q))*len(orbit(r))
        raw += weight
        rows = cross_rows(params)
        if any(row.bit_count() < 3 for row in rows[3:]):
            continue  # Some D vertex has more than six added H-neighbors.
        adj = adjacency(rows)
        assert min(row.bit_count() for row in adj) == 14
        admissible += 1
        labeled += weight
        failures = count_failed_halves(rows)
        failure_hist[failures] += weight
        extendable += weight * (failures == 0)

        P = matching_counter(adj)
        assert P(plant) == P(plant ^ ac) == 45
        plant_complement_counts.append(P(V ^ plant))
        for b in range(15, 21):
            s = pool ^ (1 << b)
            assert s.bit_count() == 12 and P(s) == 0
            complement_counts.append(P(V ^ s))
        if params == (0, 0, 0):
            print("No optional additions: failed halves, P(S), P(Sc), "
                  "planted P, planted complement P:",
                  failures, P(s), P(V ^ s), P(plant), P(V ^ plant))
        P.cache_clear()

assert raw == 8192
print("Raw labeled / admissible representatives / admissible labeled / "
      "extendable labeled:", raw, admissible, labeled, extendable)
print("Failed oriented halves per admissible graph, min/max:",
      min(failure_hist), max(failure_hist), "out of", comb(24, 12))
print("Six obstruction complements, exact P range:",
      min(complement_counts), max(complement_counts))
print("Planted witness complements, exact P range:",
      min(plant_complement_counts), max(plant_complement_counts))
```
