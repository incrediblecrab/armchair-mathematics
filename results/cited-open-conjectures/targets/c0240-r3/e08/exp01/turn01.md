```python
from collections import Counter
from itertools import combinations
from math import comb
from time import monotonic

n = 31
U = (1 << n) - 1
start = monotonic()

def rot(x, k):
    k %= n
    return ((x << k) & U) | (x >> (n - k))

def bits(x):
    while x:
        b = x & -x
        yield b.bit_length() - 1
        x ^= b

def submasks(x):
    h = x
    while True:
        yield h
        if not h:
            return
        h = (h - 1) & x

# Centering fixes translations uniquely for 0 < d < 31. Multiplication
# by a unit is then the only remaining equivalence.
tables = []
for a in range(1, n):
    blocks = []
    for j in range(4):
        row = [0] * 256
        for z in range(1, 256):
            b = z & -z
            row[z] = row[z ^ b] | (1 << (a * (8*j + b.bit_length()-1) % n))
        blocks.append(row)
    tables.append(blocks)

def next_reps(prev, d):
    seen, reps = set(), []
    inv = pow(d, -1, n)
    for x in prev:
        for p in bits(U ^ x):
            y = rot(x | (1 << p), -p*inv)
            if y in seen:
                continue
            i, j, k, l = y & 255, (y >> 8) & 255, (y >> 16) & 255, y >> 24
            orb = [A[i] | B[j] | C[k] | E[l] for A,B,C,E in tables]
            seen.update(orb)
            reps.append(min(orb))
    assert n * len(seen) == comb(n, d)
    return sorted(reps)

triples = []
for a,b in combinations(range(1,n), 2):
    T = 1 | (1 << a) | (1 << b)
    if T == min(T, rot(T,-a), rot(T,-b)):
        triples.append((a,b,T))
assert n * len(triples) == comb(n,3)

def optimize(W, T):
    masks = sorted(W)
    w = [W[m] for m in masks]
    m = len(masks)
    allv = (1 << m) - 1
    singles = [i for i,x in enumerate(masks) if (x&T).bit_count() == 1]
    adj = [0]*m
    for i in singles:
        for j,y in enumerate(masks):
            if not (masks[i] & y):
                adj[i] |= 1 << j
                adj[j] |= 1 << i
    def weight(P):
        return sum(w[i] for i in bits(P))
    initial = [allv ^ sum(1 << i for i in singles)]
    for t in bits(T):
        initial.append(sum(1 << i for i,x in enumerate(masks) if (x >> t) & 1))
    best, choice = max((weight(P), P) for P in initial)
    order = sorted(singles, key=lambda i: (-adj[i].bit_count(), -w[i], i))
    nodes = 0
    def visit(P, mass):
        nonlocal best, choice, nodes
        nodes += 1
        if nodes % 2048 == 0 and monotonic()-start > 265:
            raise TimeoutError
        if mass <= best:
            return
        free, upper, pivot, rank = P, mass, -1, -1
        for i in order:
            if not (P >> i) & 1:
                continue
            nb = adj[i] & P
            if not nb:
                continue
            r = nb.bit_count()
            if r > rank:
                pivot, rank = i, r
            if (free >> i) & 1 and nb & free:
                z = nb & free
                jbit = z & -z
                free ^= (1 << i) | jbit
                upper -= min(w[i], w[jbit.bit_length()-1])
                if upper <= best:
                    return
        if pivot < 0:
            best, choice = mass, P
            return
        nb = adj[pivot] & P
        cost = weight(nb)
        take = (P ^ nb, mass-cost)
        skip = (P ^ (1 << pivot), mass-w[pivot])
        if cost <= w[pivot]:
            visit(*take)  # replacing all neighbors by pivot cannot lose weight
        else:
            visit(*skip)
            visit(*take)
    visit(allv, sum(w))
    selected = [masks[i] for i in bits(choice)]
    assert T in selected and best == sum(W[x] for x in selected)
    assert all(x & y for x,y in combinations(selected,2))
    return best, selected, nodes

def verify_excess(D, T, selected, expected):
    R = [rot(D,i) for i in range(n)]
    # Independent of the mask recurrence, multiplicity table, and optimizer.
    holes = set()
    for t in bits(T):
        holes.update(submasks(R[t]))
    wanted = set(selected)
    holes = sorted(h for h in holes
                   if sum(1 << s for s,r in enumerate(R) if h & ~r == 0) in wanted)
    assert len(holes) == expected > 1 << D.bit_count()
    assert all(any(((h | k) & ~r) == 0 for r in R)
               for i,h in enumerate(holes) for k in holes[i:])
    print("VERIFIED EXCESS: D,T,selected masks,count =",
          list(bits(D)), list(bits(T)), selected, len(holes), flush=True)

prev = [0]
for d in range(1, 9):
    reps = next_reps(prev, d)
    prev = reps
    stats = Counter()
    peak = None
    peak_solved = None
    try:
        for D in reps:
            if monotonic()-start > 265:
                raise TimeoutError
            R = [rot(D,i) for i in range(n)]
            onepoint = {p: sum(1 << i for i,r in enumerate(R) if (r >> p) & 1)
                        for p in bits(D)}
            # Each mask containing witness 0 has all its holes inside D.
            local = [U]
            for p in bits(D):
                v = onepoint[p]
                local += [x & v for x in local]
            counts = Counter(local)
            E = {x:w for x,w in counts.items() if x.bit_count() >= 3}
            A = sum(E.values())
            P = [0] + [(1 << (D & R[i]).bit_count()) - counts.get(1 | (1 << i),0)
                       for i in range(1,n)]
            for a,b,T in triples:
                if T not in E:
                    continue
                # A realized mask T is equivalent to M(intersection of its
                # translates) = T; explicitly check this for each tested T.
                core = D & R[a] & R[b]
                assert sum(1 << i for i,r in enumerate(R) if not core & ~r) == T
                total = 3*A - P[a] - P[b] - P[b-a] + (1 << core.bit_count())
                stats["closed"] += 1
                item = (total,D,T)
                if peak is None or total > peak[0]:
                    peak = item
                if total <= 1 << d:
                    stats["pruned"] += 1
                    continue
                W = {rot(x,t):w for t in (0,a,b) for x,w in E.items()}
                assert sum(W.values()) == total
                opt, selected, nodes = optimize(W,T)
                stats["solved"] += 1
                stats["nodes"] += nodes
                if peak_solved is None or opt > peak_solved[0]:
                    peak_solved = (opt,total,D,T)
                if opt > 1 << d:
                    verify_excess(D,T,selected,opt)
                    raise SystemExit
            stats["finished_D"] += 1
    except TimeoutError:
        print("PARTIAL d", d, "of", len(reps), dict(stats),
              "peak_raw",peak,"peak_solved",peak_solved, flush=True)
        break
    print("COMPLETE d", d, "threshold",1 << d, dict(stats),
          "peak_raw=(mass,D,T)",peak, "peak_solved=(opt,raw,D,T)",peak_solved,
          "seconds",round(monotonic()-start,1), flush=True)
```
