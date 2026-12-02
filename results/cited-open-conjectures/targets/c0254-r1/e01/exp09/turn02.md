```python
from itertools import product, permutations, combinations
from functools import lru_cache
from collections import Counter, defaultdict
from math import prod

# Exhaust all n=5 matchings. Every pair of columns is within cyclic span 2.
n = 5
R = range(4)
C = range(n)
pairs = list(combinations(R, 2))
V = range(20)
def vertex(r, j): return 5*r + j

# At n=5 the cyclic trace can be contracted by listing its closed walks
# for one row first. A bit in a truth table represents four such row words.
words = [x for x in product(range(2), repeat=n)
         if all(not (x[j-1] == x[j] == x[(j+1)%n]) for j in C)]
assert len(words) == 10 and {sum(x) for x in words} == {2, 3}
# Even 2-factor iff proper 3-edge-coloring: choose a missing color at each
# vertex from the colors of the two row edges. Fix global color permutation.
edges = [e for e in product(range(3), repeat=n) if all(e[j-1] != e[j] for j in C)]
missing = [[tuple(3-e[j-1]-e[j] for j in C) for e in edges
            if r or e[:2] == (0, 1)] for r in R]
assert list(map(len, missing)) == [5, 30, 30, 30]

def table(rows, r, predicate):
    sizes = list(map(len, rows))
    step = prod(sizes[r+1:])
    period = step*sizes[r]
    block = sum(((1 << step)-1) << (i*step) for i, x in enumerate(rows[r]) if predicate(x))
    return block * (((1 << prod(sizes))-1) // ((1 << period)-1))

rows = [words]*4
ALL = (1 << 10000)-1
EC = (1 << prod(map(len, missing)))-1
spin, used, color = {}, {}, {}
for r in R:
    for j in C:
        v = vertex(r, j)
        spin[v] = table(rows, r, lambda x: x[j])
        used[v] = table(rows, r, lambda x: x[j] in (x[j-1], x[(j+1)%5]))
        color[v] = [table(missing, r, lambda m: m[j] == a) for a in range(3)]
weights = Counter()
major = [table(rows, r, lambda x: sum(x) == 3) for r in R]
for p in product(range(2), repeat=4):
    mask = ALL
    for r in R:
        mask &= major[r] if p[r] else ALL ^ major[r]
    weights[2*sum(p)-4] |= mask
good, even = {}, {}
for u, v in combinations(V, 2):
    good[u,v] = (spin[u] ^ spin[v]) | (ALL ^ (used[u] | used[v]))
    even[u,v] = sum(a & b for a,b in zip(color[u], color[v]))

# Row data specify internal chord mates and, for each remaining vertex,
# its destination row (but not yet its mate there). Quotient by D5.
D5 = [tuple((a+s*j)%5 for j in C) for a in C for s in (-1, 1)]
def rowdata(r):
    def generate(t):
        if -1 not in t:
            yield tuple(t)
            return
        i = t.index(-1)
        for h in R:
            if h != r:
                t[i] = h
                yield from generate(t)
        t[i] = -1
        for j in C:
            if t[j] == -1 and (j-i)%5 in (2,3):
                t[i], t[j] = 4+j, 4+i
                yield from generate(t)
                t[i] = t[j] = -1
    seen = set()
    grouped = defaultdict(list)
    for t in generate([-1]*5):
        if t in seen:
            continue
        orb = set()
        for g in D5:
            s = [None]*5
            for i, h in enumerate(t):
                s[g[i]] = h if h < 4 else 4+g[h-4]
            orb.add(tuple(s))
        seen.update(orb)
        ports = tuple(tuple(vertex(r,i) for i in C if t[i] == h) for h in R)
        inner = tuple((vertex(r,i), vertex(r,t[i]-4)) for i in C if t[i] > 4+i)
        grouped[tuple(map(len, ports))].append((ports, inner, len(orb)))
    return grouped

data = [rowdata(r) for r in R]
@lru_cache(maxsize=384)
def bijections(A, B):
    out = []
    for perm in permutations(B):
        E = tuple(zip(A, perm))
        f, g = EC, ALL
        for edge in E:
            f &= even[edge]
            g &= good[edge]
        out.append((E, f, g))
    return out

seen = set()
hist, supports, reps = Counter(), Counter(), Counter()
hard = {}
for mult in product(range(6), repeat=6):
    if mult in seen:
        continue
    m = [[0]*4 for _ in R]
    for (r,h),k in zip(pairs, mult):
        m[r][h] = m[h][r] = k
    if any(sum(row) not in (1,3,5) for row in m):
        continue
    orb = {tuple(m[p[r]][p[h]] for r,h in pairs) for p in permutations(R)}
    seen.update(orb)
    for rr in product(*(data[r][tuple(m[r])] for r in R)):
        inner = tuple(e for _, ee, _ in rr for e in ee)
        mass = len(orb)*prod(k for _,_,k in rr)
        f0, g0 = EC, ALL
        for e in inner:
            f0 &= even[e]
            g0 &= good[e]
        opts = [bijections(rr[r][0][h], rr[h][0][r]) for r,h in pairs if m[r][h]]
        for choices in product(*opts):
            f = f0
            for _, ef, _ in choices:
                f &= ef
                if not f:
                    break
            if f:
                key = "even factor"
            else:
                g = g0
                for _, _, eg in choices:
                    g &= eg
                cnt = {d:(mask & g).bit_count() for d,mask in sorted(weights.items()) if mask & g}
                support = tuple(cnt)
                supports[support] += mass
                opt = min(map(abs, support), default=99)
                key = "no even factor, min |D|="+str(opt)
                score = sum(v for d,v in cnt.items() if abs(d) <= 2)
                if opt not in hard or score < hard[opt][0]:
                    witness = None
                    if opt <= 2:
                        valid = g & (weights[opt] | weights[-opt])
                        i = (valid & -valid).bit_length()-1
                        witness = [''.join(map(str,words[(i//10**(3-r))%10])) for r in R]
                    hard[opt] = (score, inner+tuple(e for ee,_,_ in choices for e in ee), cnt, witness)
            hist[key] += mass
            reps[key] += 1

# Independent inclusion-exclusion count of labeled allowed perfect matchings:
# a C5 has 1,5,5 ways of selecting 0,1,2 pairwise disjoint forbidden edges.
check = sum((-1)**sum(p)*prod((1,5,5)[k] for k in p)*prod(range(1,20-2*sum(p),2))
            for p in product(range(3), repeat=4))
assert sum(hist.values()) == check
print("n=5 all labeled matchings", check)
print("classification weighted by labeled multiplicity", dict(hist))
print("actual representatives processed (not necessarily nonisomorphic)", dict(reps))
print("unpruned exact signed supports, labeled multiplicities", dict(supports))
print("fewest quasi-bisections at each unpruned optimum: (count, matching, signed counts, witness)")
for opt in sorted(hard):
    print(opt, hard[opt])
```
