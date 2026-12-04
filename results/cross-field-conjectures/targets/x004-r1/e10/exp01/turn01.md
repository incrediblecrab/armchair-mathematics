```python
from itertools import combinations, permutations, product
from collections import Counter, defaultdict
from functools import lru_cache
from math import comb, perm, factorial
import gzip, json, os, random, tempfile
import sympy as sp

M = 12
rng = random.Random(3151208)

# Encode a move as 8*role + compressed cut. Distinct cuts at distance
# greater than one are compressed to distance two, retaining a block boundary.
def projections(n):
    out = []
    for d in range(1, n // 2 + 1):
        for gaps in product((1, 2), repeat=d-1):
            cuts = [0]
            for gap in gaps:
                cuts.append(cuts[-1] + gap)
            start = list(range(cuts[-1] + 2))
            for w in product(cuts, repeat=n):
                if any(w.count(c) < 2 for c in cuts):
                    continue
                p = start.copy()
                for c in w:
                    p[c], p[c+1] = p[c+1], p[c]
                if p == start:
                    out.append(w)
    return out

def canonical(w, equal):
    words = [w, w[::-1]]
    if equal:
        words += [tuple(c ^ 8 for c in v) for v in words[:]]
    return min(v[t:] + v[:t] for v in words for t in range(8))

def blocks(cuts):
    out = []
    for c in sorted(set(cuts)):
        if out and out[-1][-1] == c:
            out[-1].append(c+1)
        else:
            out.append([c,c+1])
    return out

def analyze(w):
    bs = [blocks([c % 8 for c in w if c // 8 == i]) for i in range(2)]
    p = [list(range(b[-1][-1]+1)) for b in bs]
    path, labels = [], []
    for c in w:
        path.append(tuple(tuple(q) for q in p))
        i, j = divmod(c,8)
        x, y = p[i][j:j+2]
        labels.append((i,min(x,y),max(x,y)))
        p[i][j], p[i][j+1] = y,x
    assert path[0] == tuple(tuple(q) for q in p)
    if len(set(path)) < 8:
        return None
    shortcut = False
    for t in range(8):
        i = w[t] // 8
        for h in range(1,8):
            if w[(t+h-1)%8] // 8 != i:
                break
            if h >= 3:
                a, b = path[t][i], path[(t+h)%8][i]
                ds = [j for j in range(len(a)) if a[j] != b[j]]
                if len(ds) == 2 and ds[1] == ds[0]+1:
                    shortcut = True
    return bs, labels, shortcut

catalog = {}
for n in (2,4,6):
    catalog[n] = projections(n)
print("Closed compressed projection words:", {n:len(v) for n,v in catalog.items()})
templates = []
for n in (2,4):
    words = set()
    for pos in combinations(range(8),n):
        ix = set(pos)
        for a,b in product(catalog[n],catalog[8-n]):
            ia, ib = iter(a), iter(b)
            w = tuple(next(ia) if t in ix else 8+next(ib) for t in range(8))
            words.add(canonical(w,n==4))
    simple = 0
    shortcut = 0
    for w in sorted(words):
        info = analyze(w)
        if info is not None:
            simple += 1
            shortcut += info[2]
            templates.append((n,w,*info))
    print("Split", (n,8-n), "dihedral shapes",len(words),
          "simple",simple,"with fixed-opponent best-response shortcut",shortcut)

# Strict gains only: vacuous truthful-order constraints here since both
# loop-entry reports may be dishonest. Gordan's alternative is exact.
@lru_cache(maxsize=16384)
def strictly_separable(rows):
    if any(tuple(-x for x in v) in rows for v in rows):
        return False
    T = sp.Matrix(rows).T
    if T.rank() == len(rows):
        return True
    for k in range(2,len(rows)+1):
        for ix in combinations(range(len(rows)), k):
            ker = T[:,list(ix)].nullspace()
            if len(ker) == 1 and (all(x > 0 for x in ker[0]) or
                                  all(x < 0 for x in ker[0])):
                return False
    return True

def lift(bs, names):
    chunks = [tuple(names[j] for j in b) for b in bs]
    free = sorted(set(range(M)) - set(names))
    tokens = [None]*len(chunks) + free
    rng.shuffle(tokens)
    it = iter(chunks)
    return tuple(x for token in tokens
                 for x in (next(it) if token is None else (token,)))

def rr(p):
    used = mask = 0
    k = [0,0]
    picks = []
    for t in range(M):
        i = t & 1
        while used & (1 << p[i][k[i]]):
            k[i] += 1
        x = p[i][k[i]]
        used |= 1 << x
        if not i:
            mask |= 1 << x
        picks.append(x)
    return mask,picks

def probe(start, moves, ct, survivors):
    p = [list(q) for q in start]
    old, order = rr(p)
    deltas = [[],[]]
    occurrences = []
    for i,c in moves:
        x,y = p[i][c:c+2]
        p[i][c],p[i][c+1] = y,x
        new, nxt = rr(p)
        if old == new:
            return
        tau = next(j for j in range(M) if order[j] != nxt[j])
        assert tau%2 == i and {order[tau],nxt[tau]} == {x,y}
        occurrences.append((M-tau,(i,min(x,y),max(x,y))))
        pos,neg = new & ~old, old & ~new
        if i:
            pos,neg = neg,pos
        deltas[i].append((pos,neg))
        old,order = new,nxt
    assert tuple(tuple(q) for q in p) == start
    ct["all eight allocation-changing"] += 1
    labels = set(e for _,e in occurrences)
    least = min(h for h,_ in occurrences)
    anchored = any(h == least and any(
        f != e and not set(e[1:]).isdisjoint(f[1:]) for f in labels)
        for h,e in occurrences)
    ct["all changing, shared minimum"] += anchored
    for ds in deltas:
        if any((neg,pos) in ds for pos,neg in ds):
            return
    ct["no opposite gain rows"] += 1
    for ds in deltas:
        rows = tuple(sorted(set(tuple(((pos>>j)&1)-((neg>>j)&1)
                                      for j in range(M)) for pos,neg in ds)))
        if not strictly_separable(rows):
            return
    ct["strict-gain feasible"] += 1
    ct["strict feasible, no shared minimum"] += not anchored
    survivors.append((start,moves,occurrences))

work = defaultdict(Counter)
stats = defaultdict(Counter)
survivors = []
for n,w,bs,local_labels,shortcut in templates:
    a,b = (v[-1][-1]+1 for v in bs)
    internal = any(i == j and (x,y) != (u,v) and {x,y} & {u,v}
                   for i,x,y in local_labels for j,u,v in local_labels)
    for k in range(min(a,b)+1):
        if not internal and k == 0:
            continue
        marked = a+b-k
        assert marked <= 7
        ng = comb(a,k)*perm(b,k)
        na,nb = map(len,bs)
        marked_layouts = (factorial(na+b-k)//factorial(na) *
                          (factorial(nb+a-k)//factorial(nb)))
        work[n]["overlap gluings"] += ng
        work[n]["marked layouts before parity/cancellation"] += ng*marked_layouts
        if not shortcut:
            work[n]["marked layouts without run shortcut"] += ng*marked_layouts
        for left in combinations(range(a),k):
            for right in permutations(range(b),k):
                shared = dict(zip(right,left))
                fresh = iter(range(a,marked))
                bn = tuple(shared[j] if j in shared else next(fresh) for j in range(b))
                names = (tuple(range(a)),bn)
                # Full 12-item lifts, both choices of first picker. Reflection
                # is harmless at the strict-only stage (negate both utilities).
                for flip in range(2):
                    for rep in range(4):
                        p = tuple(lift(bs[i],names[i]) for i in range(2))
                        moves = tuple((c//8 ^ flip, p[c//8].index(names[c//8][c%8]))
                                      for c in w)
                        start = p[::-1] if flip else p
                        stats[n]["full 12-item lifts"] += 1
                        probe(start,moves,stats[n],survivors)

for n in (2,4):
    print("Split", (n,8-n), dict(work[n]),dict(stats[n]))
fd, filename = tempfile.mkstemp(prefix="irr8-catalog-",suffix=".json.gz")
with os.fdopen(fd,"wb") as raw, gzip.open(raw,"wt") as f:
    json.dump({"templates":[[n,w,shortcut] for n,w,_,_,shortcut in templates],
               "strict_survivors":survivors},f)
print("Generated catalog and all sampled strict survivors:",filename)
```
