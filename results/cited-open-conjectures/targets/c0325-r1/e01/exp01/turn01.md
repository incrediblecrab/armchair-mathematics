```python
from itertools import combinations, product
from collections import Counter, defaultdict
from fractions import Fraction
from math import gcd
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType
from pysat.solvers import Solver

def line(P, Q):
    x, y = P
    dx, dy = Q[0] - x, Q[1] - y
    g = gcd(dx, dy)
    dx, dy = dx // g, dy // g
    if dx < 0 or (dx == 0 and dy < 0):
        dx, dy = -dx, -dy
    return dx, dy, dx*y - dy*x

def colorings(n, word):
    pts = [(x, y) for x, c in enumerate(word) if c for y in range(n)]
    pool = IDPool()
    v = {p: pool.id(p) for p in pts}
    clauses = [[v[p] for p in pts if p[1] == 0]]
    for x, c in enumerate(word):
        if c:
            clauses.append([v[(x, y)] for y in range(n)])
    for fn, bound in ((CardEnc.atleast, 8), (CardEnc.atmost, 13)):
        clauses.extend(fn(lits=list(v.values()), bound=bound, vpool=pool,
                          encoding=EncType.seqcounter).clauses)

    lines = defaultdict(set)
    for p, q in combinations(pts, 2):
        lines[line(p, q)].update((p, q))
    witnesses = defaultdict(list)
    vertical = []
    for (dx, dy, k), points in lines.items():
        sides = [[p for p in sorted(points) if word[p[0]] == c] for c in (1, 2)]
        if dx == 0:
            for p, q in combinations(sorted(points), 2):
                w = pool.id()
                clauses.extend(([-w, v[p]], [-w, v[q]]))
                vertical.append(w)
            continue
        for own, opp in (sides, sides[::-1]):
            for p, q in combinations(own, 2):
                clauses.append([-v[p], -v[q]] + [v[s] for s in opp])
                if opp:
                    w = pool.id()
                    clauses.extend(([-w, v[p]], [-w, v[q]]))
                    for s in opp:
                        witnesses[s].append(w)
        for p, q in combinations(sides[0], 2):
            for r, s in combinations(sides[1], 2):
                clauses.append([-v[p], -v[q], -v[r], -v[s]])
    clauses.append(vertical)
    clauses.extend([[-v[p]] + witnesses[p] for p in pts])

    with Solver(name='g4', bootstrap_with=clauses) as sat:
        while sat.solve():
            pos = {k for k in sat.get_model() if k > 0}
            chosen = [p for p in pts if v[p] in pos]
            sat.add_clause([-v[p] if v[p] in pos else v[p] for p in pts])
            yield tuple(tuple(p for p in chosen if word[p[0]] == c) for c in (1, 2))

def orbit(R, B):
    xmax = max(x for x, y in R+B)
    ymax = max(y for x, y in R+B)
    ans = set()
    for fx, fy in product((False, True), repeat=2):
        def transform(S):
            return tuple(sorted((xmax-x if fx else x, ymax-y if fy else y) for x, y in S))
        a, b = transform(R), transform(B)
        ans.update(((a, b), (b, a)))
    return ans

def verify_filter(R, B):
    assert set(x for x,y in R).isdisjoint(x for x,y in B)
    lines = defaultdict(set)
    for p, q in combinations(R+B, 2):
        lines[line(p, q)].update((p, q))
    bad = set()
    repeated = False
    types = Counter()
    for (dx, dy, k), pts in lines.items():
        r, b = pts.intersection(R), pts.intersection(B)
        if dx == 0:
            assert not (r and b)
            repeated = True
        else:
            assert min(len(r), len(b)) == 1
            if len(r) >= 2:
                bad.update(b)
            if len(b) >= 2:
                bad.update(r)
        types[(int(dx == 0), len(r), len(b))] += 1
    assert repeated and bad == set(R+B)
    return dict(sorted(types.items()))

def chambers(P):
    # Decone to y=1: p is positive, other inequalities are i*x+j+z>0.
    cuts = sorted({Fraction(b-j, i-a) for (i,j),(a,b) in combinations(P, 2) if i != a})
    samples = [cuts[0]-1, cuts[-1]+1] + [(s+t)/2 for s,t in zip(cuts, cuts[1:])]
    masks = set()
    for x in samples:
        heights = [-(i*x.numerator+j*x.denominator) for i,j in P]
        order = sorted(range(len(P)), key=heights.__getitem__)
        assert len(set(heights)) == len(P)
        m = 1
        masks.add(m)
        for k in order:
            m |= 1 << (k+1)
            masks.add(m)
    full = (1 << (len(P)+1))-1
    return sorted(masks | {m ^ full for m in masks})

def missing_join(M, base):
    S = sorted(m ^ base for m in M)
    up = [sum(1 << j for j,y in enumerate(S) if (x & y) == x) for x in S]
    for i, j in combinations(range(len(S)), 2):
        u = up[i] & up[j]
        k = (u & -u).bit_length()-1
        if u & ~up[k]:
            mins = []
            while u:
                h = (u & -u).bit_length()-1
                mins.append(S[h])
                u &= ~up[h]
            assert len(mins) >= 2
            return S[i], S[j], mins
    return None

def analyze(R, B):
    types = verify_filter(R, B)
    a, b = len(R), len(B)
    M = chambers(R+B)
    assert len(M) == 2*(a+1)*(b+1)
    target = [0]*(a+b+2)
    for i,j,k in product(range(2), range(a+1), range(b+1)):
        target[i+j+k] += 1
    mismatch = defaultdict(list)
    match = []
    for base in M:
        h = [0]*len(target)
        for m in M:
            h[(m ^ base).bit_count()] += 1
        if h == target:
            match.append(base)
        else:
            d = next(i for i in range(len(h)) if h[i] != target[i])
            mismatch[(d,h[d],target[d])].append(base)
    failures = {}
    good = None
    for base in match:
        witness = missing_join(M, base)
        if witness is None:
            good = base
            break
        failures[base] = witness
    cert = dict(red=R, blue=B, regions=len(M), line_types=types, target=target,
                matching_bases=match, first_mismatch=dict(sorted(mismatch.items())),
                lattice_base=good, missing_joins=failures)
    return len(match), good, cert

def search(n):
    seen = set()
    summary = Counter()
    placements = Counter()
    example = hit = None
    patterns = 0
    # Each color needs two distinct columns to supply a nonvertical bad triple
    # for the other color. Normalize translation and the color of the left column.
    for width in range(4, n+1):
        for tail in product(range(3), repeat=width-1):
            word = (1,)+tail
            if not word[-1] or min(word.count(1), word.count(2)) < 2:
                continue
            rev = word[::-1]
            if rev[0] == 2:
                rev = tuple(3-c if c else 0 for c in rev)
            if rev < word:
                continue
            patterns += 1
            for R, B in colorings(n, word):
                orb = orbit(R, B)
                key = min(orb)
                if key in seen:
                    continue
                seen.add(key)
                R, B = key
                matches, good, cert = analyze(R, B)
                size = tuple(sorted((len(R), len(B))))
                summary[(size, cert['regions'], matches, good is not None)] += 1
                height = 1 + max(y for x,y in R+B)
                placements[size] += len(orb)*(n-width+1)*(n-height+1)
                if example is None:
                    example = cert
                if good is None and hit is None:
                    hit = cert
                    print('DECISIVE CERTIFICATE', n, hit, flush=True)
    print('GRID', n, 'SAT column patterns', patterns, 'distinct symmetry orbits', len(seen),
          'labeled placements by sizes', dict(sorted(placements.items())),
          'orbits by (sizes,regions,polynomial-matching bases,has joint success)',
          dict(sorted(summary.items())), flush=True)
    if example is not None and hit is None:
        print('EXAMPLE', {k:example[k] for k in
              ('red','blue','target','regions','matching_bases','lattice_base')}, flush=True)

for n in (5, 6):
    search(n)
```
