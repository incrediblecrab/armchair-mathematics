```python
from collections import Counter, defaultdict
from functools import reduce
from itertools import combinations
from math import comb
from operator import or_

T38 = {1:[36,37], 2:[8,9], 3:[9], 4:[7,8,9,36,37],
       5:[7,8,9,10,36,37], 31:[36,38], 32:[36,37,38], 33:[36,37]}
T39 = {1:[37,38], 2:[8,9], 3:[9], 4:[7,8,9,37,38],
       5:[7,8,9,10,37,38], 28:[34], 31:[39], 32:[37,39],
       33:[37,38,39], 34:[37,38]}

def graph(n, toggles):
    return [[(j-i >= 6) ^ (j+1 in toggles.get(i+1, ())) if i < j else False
             for j in range(n)] for i in range(n)]

def direct(g):
    n = len(g)
    total = red = blue = 0
    examples = []
    for a,b,c,d,e,f,h in combinations(range(n), 7):
        total += 1
        if g[a][b] and g[b][c] and g[c][d] and g[d][e] and g[e][f] and g[f][h] and g[a][h]:
            red += 1
        if not (g[a][h] or g[b][h] or g[b][f] or g[c][f] or g[c][e] or g[d][e]):
            blue += 1
            if len(examples) < 10:
                examples.append(tuple(z+1 for z in (a,b,c,d,e,f,h)))
    assert total == comb(n,7)
    return total, red, blue, examples

parents = {38:graph(38,T38), 39:graph(39,T39)}
seeds = defaultdict(list)
n = 37
edges = list(combinations(range(n),2))
for size,g in parents.items():
    cert = direct(g)
    print("parent", size, "(septuples, MC7, AP7, AP7 sets)", cert, flush=True)
    assert cert[1:3] == (0, 0 if size == 38 else 2)
    for deleted in combinations(range(1,size+1), size-n):
        if not all(set(deleted).intersection(t) for t in cert[3]):
            continue
        keep = [i for i in range(size) if i+1 not in deleted]
        key = tuple(g[keep[i]][keep[j]] for i,j in edges)
        seeds[key].append((size,deleted))
print("labelled seed counts", Counter(src for ds in seeds.values() for src,_ in ds),
      "distinct ordered middles", len(seeds), flush=True)

# Bit 0 is the seed; bit t+1 is the middle with exactly its t-th edge flipped.
U = (1 << (len(edges)+1))-1
def zero():
    return [[0]*n for _ in range(n)]

def union(xs):
    return reduce(or_, xs, 0)

def add(counter, m):
    t = 0
    while m:
        counter[t], m = counter[t] ^ m, counter[t] & m
        t += 1

def score_at(bits, idx):
    return sum(((m >> idx) & 1) << t for t,m in enumerate(bits))

def histogram(bits, mask):
    groups = [(0,mask)] if mask else []
    for t,m in enumerate(bits):
        nxt = []
        for v,s in groups:
            if s & ~m:
                nxt.append((v,s & ~m))
            if s & m:
                nxt.append((v+(1<<t),s & m))
        groups = nxt
    return dict(groups)

def analyse(key):
    r, blue = zero(), zero()
    for t,(i,j) in enumerate(edges):
        r[i][j] = (U if key[t] else 0) ^ (1 << (t+1))
        blue[i][j] = U ^ r[i][j]

    a = blue
    for s in range(3,8):
        q = zero()
        if s % 2:
            for j in range(n):
                acc = 0
                for i in range(j-1,-1,-1):
                    q[i][j] = blue[i][j] & acc
                    acc |= a[i][j]
        else:
            for i in range(n):
                acc = 0
                for j in range(i+1,n):
                    q[i][j] = blue[i][j] & acc
                    acc |= a[i][j]
        a = q
        if s == 5:
            D = [union(row) for row in a]
        if s == 6:
            F = [union(row[j] for row in a) for j in range(n)]
    invalid = union(union(row) for row in a)

    p = r
    paths = {}
    for s in range(3,8):
        q = zero()
        for i in range(n-s+1):
            for h in range(i+s-2,n-1):
                m = p[i][h]
                if m:
                    for j in range(h+1,n):
                        q[i][j] |= m & r[h][j]
        p = q
        if s in (5,6):
            paths[s] = [(i,j,p[i][j]) for i,j in edges if p[i][j]]
    invalid |= union(p[i][j] & r[i][j] for i,j in edges)
    valid = U & ~invalid
    assert valid & 1

    # Count endpoint pairs separately for an x-cycle, a y-cycle, and an xy-cycle.
    # Eleven bits suffice since the score is at most 3*binom(37,2).
    common = [0]*11
    for i,j,m in paths[6]:
        add(common, valid & m & F[i] & F[j])
    best = [U]*11
    cases = []
    for b in range(-1,n+1):  # -1: blue xy; n: red xy with no blue middle neighbour
        Y = D if b == -1 else [U if i<b else 0 if i==b else D[i] for i in range(n)]
        bits = common.copy()
        for i,j,m in paths[6]:
            add(bits, valid & m & Y[i] & Y[j])
        if b != -1:
            for i,j,m in paths[5]:
                add(bits, valid & m & F[i] & Y[j])
        cases.append((b,bits))
        lt = 0
        for v,w in zip(bits,best):
            lt = (~v & w) | (~(v ^ w) & lt)
        lt &= valid
        best = [w ^ ((v ^ w) & lt) for v,w in zip(bits,best)]
    return valid,best,cases,F,D

def extension(key, idx, b, F, D):
    g = [[False]*39 for _ in range(39)]
    for t,(i,j) in enumerate(edges):
        g[i+1][j+1] = key[t] ^ (idx == t+1)
    g[0][38] = b != -1
    for i in range(n):
        g[0][i+1] = bool((F[i] >> idx) & 1)
        g[i+1][38] = (bool((D[i] >> idx) & 1) if b == -1 else
                      i < b or (i > b and bool((D[i] >> idx) & 1)))
    return g

stats = defaultdict(Counter)
records = {}
for key,ds in seeds.items():
    valid,best,cases,F,D = analyse(key)
    weights = Counter(size for size,_ in ds)
    weights["distinct seed"] = 1
    for mode,mask in (("seed",1),("one flip",valid & ~1)):
        groups = histogram(best,mask)
        if not groups:
            continue
        v = min(groups)
        idx = (groups[v] & -groups[v]).bit_length()-1
        for source,mult in weights.items():
            label = (source,mode)
            for score,scenarios in groups.items():
                stats[label][score] += mult*scenarios.bit_count()
            if label not in records or v < records[label][0]:
                b = next(b for b,bits in cases if score_at(bits,idx) == v)
                desc = next((d for d in ds if d[0] == source), ds[0])
                flip = tuple(z+1 for z in edges[idx-1]) if idx else None
                records[label] = (v,desc,flip,b,extension(key,idx,b,F,D))

for label,c in stats.items():
    score,desc,flip,b,g = records[label]
    print(label, "avoiding middles (with seed multiplicity)", sum(c.values()),
          "lowest score:frequency", sorted(c.items())[:8],
          "best example (parent/deletions, flip in [37], xy/b)",
          desc, flip, "blue" if b==-1 else "red/infinity" if b==n else f"red/{b+1}")

score,desc,flip,b,g = min(records.values(), key=lambda rec:rec[0])
cert = direct(g)
toggles = {i+1:[j+1 for j in range(i+1,39) if g[i][j] != (j-i>=6)]
           for i in range(39)}
print("best extension", "score",score, "parent/deletions",desc, "flip",flip,
      "red edges",sum(map(sum,g)), "direct (septuples, MC7, AP7, AP7 sets)",cert)
print("full [39] toggles from red iff j-i>=6:", {i:js for i,js in toggles.items() if js})
assert cert[2] == 0 and (cert[1] == 0) == (score == 0)
```
