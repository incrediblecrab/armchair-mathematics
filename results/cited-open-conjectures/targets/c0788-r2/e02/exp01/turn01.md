```python
from collections import Counter, defaultdict, deque
from itertools import combinations
from random import Random
from time import monotonic

rng = Random(261119508)
P = range(81)
F = (1 << 81) - 1
bit = [1 << p for p in P]
def pt(x, y): return x % 9 + 9 * (y % 9)
add = [[pt(a % 9 + b % 9, a // 9 + b // 9) for b in P] for a in P]
mul = [[pt(k * (a % 9), k * (a // 9)) for a in P] for k in range(9)]
neg = mul[8]
low = [sum(bit[p] for p in P if p % 9 < 9-d) for d in range(9)]
shiftdata = [(p % 9, 9-p % 9, low[p % 9], F ^ low[p % 9],
              p//9*9, 81-p//9*9) for p in P]
def shift(s, p):
    l, r, a, b, u, v = shiftdata[p]
    h = ((s & a) << l) | ((s & b) >> r)
    return ((h << u) & F) | (h >> v)
assert all(shift(bit[p], q) == bit[add[p][q]] for p in P for q in P)

def members(s):
    while s:
        b = s & -s
        yield b.bit_length()-1
        s ^= b

# D[j] encodes -Sigma_j. Descending updates disallow reuse of a point.
def insert(D, p, size):
    for j in range(min(size, 9), 0, -1):
        if D[j] != F:
            D[j] |= shift(D[j-1], neg[p])

# A 14-set has a unique centroid since 14^{-1} = 2 mod 9.
def centered(B):
    t = pt(-2*sum(p % 9 for p in B), -2*sum(p // 9 for p in B))
    return tuple(add[t][p] for p in B)

def det(p, q):
    return ((p % 9)*(q // 9) - (p // 9)*(q % 9)) % 9

# A centered set's affine stabilizer consists of linear maps. Determine
# whether it is trivial by testing the possible images of a basis.
def asymmetric(C):
    S = set(C)
    buckets = defaultdict(list)
    for p in C:
        buckets[tuple(mul[k][p] in S for k in range(2, 9))].append(p)
    choices = {p: v for v in buckets.values() for p in v}
    basis = min(((len(choices[p])*len(choices[q]), p, q)
                 for p in C for q in C if det(p,q) % 3), default=None)
    if basis is None:
        return False  # Some nonidentity I+3M fixes the spanned submodule.
    _, p, q = basis
    inv = pow(det(p,q), -1, 9)
    coords = [(det(t,q)*inv % 9, det(p,t)*inv % 9) for t in C]
    for u in choices[p]:
        for v in choices[q]:
            if (u,v) != (p,q) and det(u,v) % 3:
                if all(add[mul[a][u]][mul[b][v]] in S for a,b in coords):
                    return False
    return True

# Independent enumeration: the low seven bits hold the ordinary x-sum
# without carrying, since a nine-subset has x-sum at most 72.
def direct(B, j):
    packed = [(p % 9) + 128*(p // 9) for p in B]
    for c in combinations(packed, j):
        s = sum(c)
        yield pt(s % 128, s // 128)

bank = {k: deque(maxlen=1500) for k in range(11,17)}
bank[16].append(tuple(pt(x,y) for y in (0,1) for x in range(1,9)))
seen = set()
origins, stalls, totals, funnel = Counter(), Counter(), Counter(), Counter()
first_blocked = None
winner = None
start = monotonic()
for trial in range(100000):
    if monotonic()-start > 215:
        break
    fresh = rng.random() < 0.27
    if fresh:
        B, taboo = [], 0
    else:
        k = rng.choice([k for k in (11,12,13,14,14,15,15,16,16) if bank[k]])
        old = rng.choice(bank[k])
        keep = rng.randint(max(5,k-7), min(14,k-1))
        B = rng.sample(old, keep)
        taboo = sum(bit[p] for p in old) if rng.random() < 0.65 else 0
    D = [1] + [0]*9
    used = 0
    for i,p in enumerate(B, 1):
        insert(D, p, i)
        used |= bit[p]
    lookahead = rng.random() < 0.5
    while len(B) < 14:
        V = F & ~(used | D[8])
        if not V:
            break
        options = list(members((V & ~taboo) or V))
        if lookahead and len(B) >= 9 and len(options) > 1:
            sample = rng.sample(options, min(5,len(options)))
            p = max(sample, key=lambda a:
                    (V & ~(bit[a] | shift(D[7],neg[a]))).bit_count())
        else:
            p = rng.choice(options)
        B.append(p)
        insert(D, p, len(B))
        used |= bit[p]
    if len(B) < 14:
        stalls[len(B)] += 1
        if len(B) in bank:
            bank[len(B)].append(tuple(B))
        continue
    assert not (D[9] & 1) and used.bit_count() == 14
    C = centered(B)
    key = sum(bit[p] for p in C)
    if key in seen:
        continue
    seen.add(key)
    origins["empty" if fresh else "regrowth/deletion"] += 1
    if len(seen) <= 3:
        for j in (6,7,8,9):
            assert D[j] == sum(bit[neg[s]] for s in set(direct(B,j)))
    bank[14].append(tuple(B))
    V = list(members(F & ~(used | D[8])))
    N = {x:set() for x in V}
    edges = []
    for x,y in combinations(V,2):
        if not (D[7] & bit[add[x][y]]):
            edges.append((x,y))
            N[x].add(y)
            N[y].add(x)
    nt = 0
    for x,y in edges:
        for z in N[x] & N[y]:
            if z <= y:
                continue
            nt += 1
            s = add[add[x][y]][z]
            if not (D[6] & bit[s]):
                winner = B + [x,y,z]
                break
            if first_blocked is None:
                A = B + [x,y,z]
                count = sum(t == 0 for t in direct(A,9))
                assert count == sum(t == neg[s] for t in direct(B,6)) > 0
                first_blocked = (B.copy(), (x,y,z), count)
        if winner: break
    totals.update(vertices=len(V), edges=len(edges), triangles=nt)
    asym = asymmetric(C)
    funnel[(asym, "seed")] += 1
    for tag, val in (("has_vertex",V), ("has_edge",edges), ("has_triangle",nt)):
        if val: funnel[(asym,tag)] += 1
    if winner: break
    if V: bank[15].append(tuple(B+[rng.choice(V)]))
    if edges: bank[16].append(tuple(B)+rng.choice(edges))

def xy(A): return [(p % 9,p // 9) for p in A]
print("distinct seeds (even modulo translations):",len(seen), "origins:",dict(origins))
print("extension totals:",dict(totals))
for a in (True,False):
    print("trivial affine stabilizer:",a,
          {k:funnel[a,k] for k in ("seed","has_vertex","has_edge","has_triangle")})
if first_blocked:
    B,T,c = first_blocked
    print("first blocked triangle: seed",xy(B),"triple",xy(T),"direct zero count",c)
if winner:
    counts = Counter(direct(winner,9))
    assert len(set(winner)) == 17 and sum(counts.values()) == 24310 and counts[0] == 0
    print("COUNTEREXAMPLE:",xy(winner),"nine-subsets:",sum(counts.values()),"zero:",counts[0])
else:
    print("passing triangles: 0; all triangles exhausted on each counted seed")
```
