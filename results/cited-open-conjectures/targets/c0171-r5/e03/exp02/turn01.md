```python
from collections import Counter
from functools import lru_cache
from math import isqrt
import sympy as sp

Q = 10**24

@lru_cache(None)
def bounds(p):
    a = isqrt(Q*Q // p)
    return a, a + int(a*a*p != Q*Q)

def score(products, r):
    P = tuple(sorted(products))
    return (sum(bounds(p)[0] for p in P) - r*Q,
            sum(bounds(p)[1] for p in P) - r*Q, P, r)

@lru_cache(None)
def radical(P, r):
    return sum(k/sp.sqrt(p) for p, k in Counter(P).items()) - r

def cmp(a, b):
    if a[0] > b[1]: return 1
    if a[1] < b[0]: return -1
    if a[2:] == b[2:]: return 0
    return int(sp.sign(sp.simplify(radical(*a[2:]) - radical(*b[2:]))))

zero, one = score((), 0), score((), -1)

def bits(x):
    while x:
        b = x & -x
        yield b
        x -= b

def distances(A):
    full = (1 << len(A)) - 1
    out = []
    for i in range(len(A)):
        front = seen = 1 << i
        e = 0
        while seen != full:
            new = 0
            for b in bits(front):
                new |= A[b.bit_length()-1]
            front = new & ~seen
            assert front
            seen |= front
            e += 1
        out.append((e, front))
    return out

def minimal_covers(rows):
    rows = sorted(set(rows), key=lambda x: (x.bit_count(), x))
    clauses = []
    for row in rows:
        if not any((c & row) == c for c in clauses):
            clauses.append(row)
    def visit(s, forbidden):
        chosen = None
        for c in clauses:
            if c & s: continue
            opts = c & ~forbidden
            if not opts: return
            if chosen is None or opts.bit_count() < chosen.bit_count():
                chosen = opts
        if chosen is None:
            private = {c & s for c in clauses}
            if all(b in private for b in bits(s)):
                yield s
            return
        for b in bits(chosen):
            yield from visit(s | b, forbidden)
            forbidden |= b
    yield from visit(0, 0)

def adjacency(n, E):
    A = [0]*n
    for u,v in E:
        A[u] |= 1 << v
        A[v] |= 1 << u
    return A

def edge_products(E, d):
    return [d[u]*d[v] for u,v in E]

best = None
best_record = None
by_rank = {}
tot = Counter()

# Bit 2*i+j denotes the chord i -- (i+2+j) mod n, j=0,1.
# For n>=7 these are all distinct. Grow every endpoint-connected
# chord set, quotienting by rotations only. Remove periodic final sets.
for n in (7,8,9,10,11,12,13,14,16,18,24):
    M = 2*n
    mask = (1 << M)-1
    chords = [(i,(i+s)%n) for i in range(n) for s in (2,3)]
    rim = [(i,(i+1)%n) for i in range(n)]
    incident = [0]*n
    for j,(u,v) in enumerate(chords):
        incident[u] |= 1 << j
        incident[v] |= 1 << j
    touch = [incident[u] | incident[v] for u,v in chords]
    def rotations(w):
        for _ in range(n):
            yield w
            w = ((w << 2) & mask) | (w >> (M-2))
    def canonical(w):
        return min(rotations(w))
    current = {1,2}
    stats = Counter()
    for k in range(2,7):
        nxt = set()
        for w in current:
            options = 0
            for b in bits(w):
                options |= touch[b.bit_length()-1]
            for b in bits(options & ~w):
                nxt.add(canonical(w | b))
        current = nxt
        if k < 4: continue
        for w in sorted(current):
            if sum((w & t).bit_count() >= 2 for t in incident) < 3: continue
            if sum(v == w for v in rotations(w)) != 1: continue
            stats["cores"] += 1
            ch = [chords[b.bit_length()-1] for b in bits(w)]
            E = rim + ch
            A = adjacency(n,E)
            d = [v.bit_count() for v in A]
            ef = distances(A)
            r = min(e for e,f in ef)
            core = score(edge_products(E,d), r)
            if cmp(core,zero) < 0:
                print("NEGATIVE CORE",n,ch,r,Counter(core[2]),flush=True)
                raise SystemExit
            if cmp(core,one) >= 0: continue
            stats["survivors"] += 1
            rows = [f for e,f in ef if e == r]
            opt = None
            support = None
            for s in minimal_covers(rows):
                stats["minimal_covers"] += 1
                S = tuple(b.bit_length()-1 for b in bits(s))
                dn = [x + ((s >> i) & 1) for i,x in enumerate(d)]
                # Evaluating the augmented edge sum directly includes
                # every adjacent-support interaction in L.
                g = score(edge_products(E,dn) + [dn[i] for i in S], r+1)
                if opt is None or cmp(g,opt) < 0:
                    opt,support = g,S
            assert opt is not None
            if cmp(opt,core) < 0: stats["gap_improved"] += 1
            if k+1 not in by_rank or cmp(opt,by_rank[k+1]) < 0:
                by_rank[k+1] = opt
            if best is None or cmp(opt,best) < 0:
                aug = E + [(v,n+j) for j,v in enumerate(support)]
                AA = adjacency(n+len(support),aug)
                ecc = [e for e,f in distances(AA)]
                assert min(ecc) == r+1
                cert = score(edge_products(aug,[a.bit_count() for a in AA]),min(ecc))
                assert cert == opt
                best = opt
                best_record = dict(n=n,chords=ch,support=support,old_radius=r,
                    old_centers=[i for i,(e,f) in enumerate(ef) if e==r],
                    old_products=dict(Counter(core[2])),new_ecc=ecc,
                    new_products=dict(Counter(opt[2])))
                if cmp(best,zero) < 0:
                    print("COUNTEREXAMPLE",best_record,radical(*best[2:]),flush=True)
                    raise SystemExit
    tot.update(stats)
    print("order",n,dict(stats),flush=True)

print("TOTAL",dict(tot))
for rank,g in sorted(by_rank.items()):
    print("rank",rank,"exact minimum augmented gap",radical(*g[2:]))
if best is not None:
    print("BEST",best_record,"exact gap",radical(*best[2:]))
```
