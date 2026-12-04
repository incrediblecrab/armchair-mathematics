```python
from collections import Counter
from itertools import combinations

def experiment(n):
    m, N = n // 3, n * n
    allbits = (1 << N) - 1
    rows = allbits // ((1 << n) - 1)
    low = [rows * ((1 << x) - 1) for x in range(n)]

    def neg(p):
        return (-p[0] % n, -p[1] % n)

    def bit(p):
        return 1 << (p[0] + n * p[1])

    def shift(s, p):
        x, y = p
        if x:
            s = ((s << x) & (allbits ^ low[x])) | ((s >> (n-x)) & low[x])
        if y:
            q = n*y
            s = ((s << q) & allbits) | (s >> (N-q))
        return s

    def extend(e, o, points):
        for p in points:
            q = neg(p)
            e, o = (e | shift(o, p) | shift(o, q),
                    o | shift(e, p) | shift(e, q))
        return e, o

    def segment(points):
        pts = tuple(points)
        mask = 0
        for p in pts:
            mask |= bit(p) | bit(neg(p))
        if mask.bit_count() != 2*len(pts):
            return None
        e, o = extend(1, 0, pts)
        return pts, mask, e, o

    def direct(core):
        d = [1] + [0]*n
        for i, p in enumerate(core):
            for k in range(min(n, i+1), 0, -1):
                d[k] |= shift(d[k-1], p)
        return d[n-1], d[n]

    def scan(name, jobs):
        valid = survivors = 0
        holes = Counter()
        for a, b, thirds in jobs:
            if a is None or b is None or a[1] & b[1]:
                continue
            ab = a[1] | b[1]
            e, o = extend(a[2], a[3], b[0])
            for c in thirds:
                if c is None or ab & c[1]:
                    continue
                valid += 1
                # A segment's signing masks are invariant under negation.
                if (e & c[3]) or (o & c[2]):
                    continue
                ee, oo = extend(e, o, c[0])
                assert not (oo & 1)
                P = a[0] + b[0] + c[0]
                if not survivors:
                    assert direct(P + tuple(map(neg, P))) == (ee, oo)
                survivors += 1
                holes[N-ee.bit_count()] += 1
                missing = allbits & ~(ee | ab | c[1])
                if missing:
                    i = (missing & -missing).bit_length()-1
                    z = (i % n, i // n)
                    A = P + tuple(map(neg, P)) + (z,)
                    assert len(set(A)) == 2*n-1
                    sums = direct(A)[1]
                    assert not (sums & 1)
                    print("COUNTEREXAMPLE", n, name, "P", P, "z", z,
                          "0 in O", bool(oo & 1), "-z in E", bool(ee & bit(neg(z))),
                          "size Sigma_n(A)", sums.bit_count(), flush=True)
                    raise SystemExit
        print(n, name, "valid parameter tuples", valid, "0 not in O", survivors,
              "histogram {number of missing E residues: tuples}", dict(sorted(holes.items())),
              "successful extensions", 0, flush=True)

    # Consecutive horizontal intervals, then independently tilted intervals.
    # Starts are (j*m,h_j); every height triple is tested for each slope profile.
    for slopes in [(0,0,0), (0,0,1), (0,1,-1), (0,3,-3)]:
        seg = [[segment((((j*m+i) % n, (h+s*i) % n) for i in range(L)))
                for h in range(n)]
               for j,(s,L) in enumerate(zip(slopes,(m,m,m-1)))]
        scan(("interval slopes", slopes), ((a,b,seg[2]) for a in seg[0] for b in seg[1]))

    # Step (3,0): two full order-m cosets and a third with any one hole.
    # Cosets are indexed by (x mod 3,y). Independent negations do not change
    # a core; a self-inverse coset cannot supply m-1 valid pairs for m>=3.
    labels = [(r,h) for r in range(3) for h in range(n)
              if (r,h) < ((-r)%3,(-h)%n)]
    cosets = [tuple((r+3*i,h) for i in range(m)) for r,h in labels]
    full = [segment(c) for c in cosets]
    cut = [segment(c[:i]+c[i+1:]) for c in cosets for i in range(m)]
    scan("order-m cosets, all offsets and holes",
         ((a,b,cut) for a,b in combinations(full,2)))

for n in (9,15,21,27,33,45):
    experiment(n)
```
