```python
from itertools import combinations
from collections import Counter

def rot(x, d, t):
    return ((x << d) | (x >> (t - d))) & ((1 << t) - 1)

def expand(pair, t):
    L = (1 << t) - 1
    return [rot(m & L, i, t) | (rot(m >> t, i, t) << t)
            for m in pair for i in range(t)]

def bits(x):
    while x:
        b = x & -x
        yield b.bit_length() - 1
        x ^= b

def deletion_masks(n, k):
    return [sum(1 << v for v in S) for S in combinations(range(n), k)]

def block(t, outdeg, indeg):
    n = 2*t
    L = (1 << t) - 1
    full = (1 << n) - 1
    options = [
        [sum(1 << v for v in C)
         for C in combinations([v for v in range(n) if v != j*t], outdeg[j])]
        for j in range(2)
    ]
    models = [(a, b) for a in options[0] for b in options[1]
              if ((a & L).bit_count() + (b & L).bit_count(),
                  (a >> t).bit_count() + (b >> t).bit_count()) == indeg]

    # For every local partition X,S,Y, store the bitset of internal
    # completions having no arc X -> Y.
    cuts = {}
    for k in range(3):
        for S in deletion_masks(n, k):
            rest = full ^ S
            X = rest
            parts = []
            while True:
                parts.append([X, rest ^ X, 0])
                if X == 0:
                    break
                X = (X-1) & rest
            cuts[S] = parts
    for j, pair in enumerate(models):
        rows = expand(pair, t)
        union = [0] * (full + 1)
        for X in range(1, full + 1):
            b = X & -X
            union[X] = rows[b.bit_length()-1] | union[X ^ b]
        bit = 1 << j
        for parts in cuts.values():
            for p in parts:
                if not (union[p[0]] & p[1]):
                    p[2] |= bit
    return models, {S: [p for p in parts if p[2]] for S, parts in cuts.items()}

def scan(t, r, s, d, A, B):
    amodels, acuts = A
    bmodels, bcuts = B
    L = (1 << t) - 1
    # Rectangle 0: a cut disproving strong-3. Rectangles 1..3:
    # a cut witnessing exactly the indicated index-zero heavy arc.
    rectangles = [{} for _ in range(4)]
    index = {0: 0, 1: 1, 1 << t: 2, 1 << (2*t): 3}
    for sa, ap in acuts.items():
        for sb, bp in bcuts.items():
            if sa.bit_count() + sb.bit_count() != 2:
                continue
            for xa, ya, aset in ap:
                fheads = rot((xa >> (r*t)) & L, d, t) << (s*t)
                y0, y1 = ya & L, ya >> t
                for xb, yb, bset in bp:
                    if not (xa | xb) or not (ya | yb) or fheads & yb:
                        continue
                    x0, x1 = xb & L, xb >> t
                    h = (x0 & y0) | ((x1 & y0) << t) | ((x1 & y1) << (2*t))
                    j = index.get(h)
                    if j is not None:
                        R = rectangles[j]
                        R[aset] = R.get(aset, 0) | bset
    flags = []
    for R in rectangles:
        rows = [0] * len(amodels)
        for aset, bset in R.items():
            for a in bits(aset):
                rows[a] |= bset
        flags.append(rows)
    fullB = (1 << len(bmodels)) - 1
    hist = [0]*8
    best = None
    for a in range(len(amodels)):
        strong = fullB & ~flags[0][a]
        for mask in range(8):
            bset = strong
            for j in range(3):
                w = flags[j+1][a]
                bset &= w if mask & (1 << j) else ~w
            hist[mask] += bset.bit_count()
            if bset and (best is None or mask.bit_count() > best[0]):
                b = (bset & -bset).bit_length()-1
                best = (mask.bit_count(), mask, r, s, d, amodels[a], bmodels[b])
    return hist, best

def check_example(t, best):
    score, mask, r, s, d, a, b = best
    n = 4*t
    full = (1 << n)-1
    rows = expand(a, t) + [m << (2*t) for m in expand(b, t)]
    heavy = [(2*t, 0), (3*t, 0), (3*t, t)]
    for i in range(t):
        rows[r*t+i] |= 1 << ((2+s)*t+(i+d)%t)
        for u, v in heavy:
            rows[u+i] |= 1 << (v+i)
    rev = [0]*n
    for u, m in enumerate(rows):
        assert not m & (1 << u)
        for v in bits(m):
            rev[v] |= 1 << u
    assert [(m.bit_count(), z.bit_count()) for m,z in zip(rows, rev)] == (
        [(3,4)]*(2*t) + [(4,3)]*(2*t))

    def reach(adj, root, allowed):
        seen = todo = 1 << root
        while todo:
            b = todo & -todo
            todo ^= b
            new = adj[b.bit_length()-1] & allowed & ~seen
            todo |= new
            seen |= new
        return seen

    print("best t, mask, (r,s,d), A row masks, B row masks:",
          t, mask, (r,s,d), a, b)
    print("expanded outgoing row masks:", rows)
    checks = Counter()
    for k in range(3):
        for S in deletion_masks(n, k):
            allowed = full ^ S
            root = (allowed & -allowed).bit_length()-1
            f, z = reach(rows, root, allowed), reach(rev, root, allowed)
            assert f == z == allowed
            checks[k, f.bit_count(), z.bit_count()] += 1
    print("(deleted, forward size, reverse size): multiplicity", dict(checks))
    verified = 0
    for j, (u,v) in enumerate(heavy):
        adj = rows.copy()
        adj[u] ^= 1 << v
        count = 0
        first = None
        tested = 0
        for S in deletion_masks(n, 2):
            if S & ((1 << u) | (1 << v)):
                continue
            tested += 1
            R = reach(adj, u, full ^ S)
            if R & (1 << v):
                continue
            count += 1
            if first is None:
                Y = full ^ (R | S)
                assert [(x,y) for x in bits(R) for y in bits(rows[x] & Y)] == [(u,v)]
                first = (list(bits(S)), list(bits(R)))
        verified |= int(count != 0) << j
        print("arc, pairs tested, separating pairs, first (S,R):",
              (u,v), tested, count, first)
    assert verified == mask

for t in (3, 4):
    As = [block(t, (3-int(r==0), 3-int(r==1)), (2,3)) for r in range(2)]
    Bs = [block(t, (3,2), (3-int(s==0), 3-int(s==1))) for s in range(2)]
    total = 0
    hist = [0]*8
    best = None
    for r in range(2):
        for s in range(2):
            sub = [0]*8
            for d in range(t):
                h, ex = scan(t,r,s,d,As[r],Bs[s])
                sub = [x+y for x,y in zip(sub,h)]
                if ex is not None and (best is None or ex[0] > best[0]):
                    best = ex
            size = t * len(As[r][0]) * len(Bs[s][0])
            total += size
            hist = [x+y for x,y in zip(hist,sub)]
            print("t,r,s; A,B choices; completions; strong by witness mask:",
                  t,r,s,len(As[r][0]),len(Bs[s][0]),size,sub, flush=True)
    print("TOTAL t, completions, strong, strong by mask:", t,total,sum(hist),hist)
    if best is not None:
        check_example(t,best)
```
