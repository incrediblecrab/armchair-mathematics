```python
from fractions import Fraction as Q
from itertools import combinations, combinations_with_replacement
from math import gcd, lcm
from collections import Counter

# Each point of D is u*x + v*y + c/m in Q/Z. The first two points are 0,h.
templates = [
    ("5", 1, [(i, 0, 0) for i in range(5)]),
    ("4+1", 1, [(i, 0, 0) for i in range(4)] + [(0, 1, 0)]),
    ("3+2", 1, [(i, 0, 0) for i in range(3)] + [(0, 1, 0), (1, 1, 0)]),
    ("full3+1+1", 3, [(0, 0, 0), (0, 0, 1), (0, 0, 2), (1, 0, 0), (0, 1, 0)]),
    ("full2+full2+1", 2, [(0, 0, 0), (0, 0, 1), (1, 0, 0), (1, 0, 1), (0, 1, 0)]),
]
triples = list(combinations_with_replacement(range(5), 3))

def bezout(a, b):
    r, s = abs(a), abs(b)
    p, q, u, v = 1, 0, 0, 1
    while s:
        k = r // s
        r, s, p, u, q, v = s, r % s, u, p-k*u, v, q-k*v
    p, q = p if a >= 0 else -p, q if b >= 0 else -q
    assert a*p + b*q == 1
    return p, q

def representatives(m, forms):
    sums = {tuple(sum(forms[i][j] for i in t) for j in range(3)) for t in triples}
    lines = set()
    for (a,b,c), (d,e,f) in combinations(sorted(sums), 2):
        u, v, rhs = a-d, b-e, Q(f-c, m)
        g = gcd(u, v)
        if not g:
            continue  # identically true or identically false
        if u < 0 or (u == 0 and v < 0):
            u, v, rhs = -u, -v, -rhs
        for k in range(g):
            lines.add((u//g, v//g, ((rhs+k)/g) % 1))
    lines = sorted(lines)
    base = {L: bezout(L[0], L[1]) for L in lines}

    # A primitive torus line u*x+v*y=t is parametrized bijectively by z in Q/Z.
    def point(L, z):
        u,v,t = L
        p,q = base[L]
        return ((p*t + v*z) % 1, (q*t - u*z) % 1)

    crossings = set()
    for L, (a,b,s) in combinations(lines, 2):
        u,v,t = L
        det = a*v - b*u
        if det:
            p,q = base[L]
            rhs = s - (a*p+b*q)*t
            for k in range(abs(det)):
                crossings.add(point(L, (rhs+k)/det))

    samples = set(crossings)
    for L in lines:
        k = 1
        while (pt := point(L, Q(1,k))) in crossings:
            k += 1
        samples.add(pt)
    k = 2
    while True:
        x,y = Q(1,k), Q(1,k*k)
        if all((u*x + v*y - t) % 1 for u,v,t in lines):
            samples.add((x,y))
            break
        k += 1

    reps = {}
    for x,y in samples:
        pts = [(u*x+v*y+Q(c,m)) % 1 for u,v,c in forms]
        if len(set(pts)) != 5:
            continue
        n = lcm(*(p.denominator for p in pts))
        D = tuple(int(p*n) for p in pts)
        ids = {}
        sig = tuple(ids.setdefault((D[i]+D[j]+D[k]) % n, len(ids)) for i,j,k in triples)
        if sig not in reps or (n,D) < reps[sig]:
            reps[sig] = (n,D)
    return reps, len(lines), len(crossings)

def max_clique(adj):
    best = []
    def visit(P, chosen):
        nonlocal best
        if len(chosen) > len(best):
            best = chosen
        if len(best) >= 33 or len(chosen) + P.bit_count() <= len(best):
            return
        order, rest, color = [], P, 0
        while rest:
            color += 1
            free = rest
            while free:
                bit = free & -free
                i = bit.bit_length()-1
                order.append((bit, i, color))
                rest ^= bit
                free = (free ^ bit) & ~adj[i]
        for bit, i, color in reversed(order):
            if len(best) >= 33 or len(chosen)+color <= len(best):
                return
            visit(P & adj[i], chosen+[i])
            P ^= bit
    visit((1 << len(adj))-1, [])
    return best

def test(n, D):
    A, h = set(D), D[1]
    anchored = {frozenset((a-d) % n for a in D) for d in D if (d+h) % n in A}
    if len(anchored) < 3:
        return None
    # A nontrivial stabilizer has order 5, hence D is a coset and its
    # distinct translates are disjoint. Thus here shifts label distinct hosts.
    assert not any(d and all((a+d) % n in A for a in D) for d in D)
    pool = {X for H in anchored for k in range(6) for X in combinations(sorted(H), k)}
    vertices, masks, shift_ids = [], [], {}
    for X in sorted(pool, key=lambda x: (len(x), x)):
        if not X:
            mask = -1  # empty is compatible with every pool vertex
        else:
            shifts = [(X[0]-d) % n for d in D]
            shifts = [s for s in shifts if all((x-s) % n in A for x in X)]
            if len(shifts) < 3:
                continue
            mask = sum(1 << shift_ids.setdefault(s, len(shift_ids)) for s in shifts)
        vertices.append(X)
        masks.append(mask)
    adj = [0]*len(vertices)
    for i,j in combinations(range(len(vertices)), 2):
        if masks[i] & masks[j]:
            adj[i] |= 1 << j
            adj[j] |= 1 << i
    clique = [vertices[i] for i in max_clique(adj)]
    witnesses = []
    for X,Y in combinations_with_replacement(clique, 2):
        U = set(X) | set(Y)
        candidates = [(min(U)-d) % n for d in D] if U else [0]
        witnesses.append(next(s for s in candidates if all((x-s) % n in A for x in U)))
    if len(clique) >= 33:
        print("WIN: n, D (B is its complement), omissions:", n, D, clique)
        print("Shifts in combinations_with_replacement(omissions,2) order:", witnesses)
        raise SystemExit
    return len(vertices), len(clique)

for name,m,forms in templates:
    reps, lines, crossings = representatives(m, forms)
    hist = Counter()
    skipped = large = 0
    peak = (-1,-1)
    example = None
    for n,D in sorted(reps.values()):
        ans = test(n,D)
        if ans is None:
            skipped += 1
            continue
        pool, omega = ans
        hist[omega] += 1
        large += pool >= 33
        if (omega,pool) > peak:
            peak, example = (omega,pool), (n,D)
    print(name, "lines", lines, "crossings", crossings, "valid signatures", len(reps),
          "anchor in <3 distinct hosts", skipped, "eligible pools >=33", large,
          "exact clique histogram", sorted(hist.items()),
          "peak (clique,pool), representative", peak, example, flush=True)
print("All five templates exhausted.")
```
