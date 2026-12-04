```python
from fractions import Fraction
from itertools import combinations, product
from math import gcd, isqrt

def square(n):
    return n >= 0 and isqrt(n)**2 == n

def representations(n):
    return [(isqrt(n-y*y), y) for y in range(1, isqrt(n//2)+1)
            if square(n-y*y)]

pairs = [(8282, (91, 1), (89, 19))]
pairs += [(1105, p, r) for p, r in combinations(representations(1105), 2)]
print("1105 representations:", representations(1105))

bench = {n: sum(square(1+24*i) for i in range(n)) for n in range(6, 71)}
gaps = [d for d in range(-69, 70) if d]
groups = {}
wins = []
identity = None

for norm, (x, y), (z, w) in pairs:
    assert x*x+y*y == z*z+w*w == norm
    lines = {}
    rational_gaps = positive_rotations = integral_rotations = 0

    for s, t in product((1, -1), repeat=2):
        Y, W = s*y, t*w
        A, B, F, G = x*x-Y*Y, 2*x*Y, z*z-W*W, 2*z*W
        assert A*G != B*F
        for d, e in product(gaps, repeat=2):
            C, D = e*A-d*F, e*B-d*G
            h = isqrt(C*C+D*D)
            if h*h != C*C+D*D:
                continue
            rational_gaps += 1
            dirs = ((C, -D+h), (C, -D-h)) if C else ((1, 0), (0, 1))
            for u, v in dirs:
                g = gcd(u, v)
                u, v = u//g, v//g
                if u < 0 or (u == 0 and v < 0):
                    u, v = -u, -v
                R = ((x*u-Y*v)**2, (x*v+Y*u)**2,
                     (z*u-W*v)**2, (z*v+W*u)**2)
                q = Fraction(R[0]-R[1], d)
                assert q and R[2]-R[3] == e*q
                if q < 0:
                    continue
                positive_rotations += 1
                lo, hi = min(R), max(R)
                p, b = q.numerator, q.denominator
                qr = [divmod((r-lo)*b, p) for r in R]
                if any(rem for _, rem in qr):
                    continue
                offsets = tuple(sorted({j for j, _ in qr}))
                span = offsets[-1]
                assert span == max(abs(d), abs(e)) <= 69
                integral_rotations += 1

                # Equal hi/q and offsets imply identical windows up to
                # rational square scaling: hi is a nonzero square.
                key = (Fraction(hi*b, p), offsets)
                a0, step = lo*b*b, p*b
                witness = (x, Y, z, W, d, e, u, v)
                if key not in lines or step < lines[key][1]:
                    lines[key] = (a0, step, witness)
                if norm == 8282 and witness == (91, 1, 89, 19, 69, 63, 1, 0):
                    identity = (a0, step, offsets,
                                [(i, isqrt(a0+step*i)) for i in range(70)
                                 if square(a0+step*i)])

    sizes = {k: sum(len(offsets) == k for _, offsets in lines) for k in (2, 4)}
    print("pair", (x, y), (z, w), "rational signed gap/orientations",
          rational_gaps, "positive rotations", positive_rotations,
          "integral rotations", integral_rotations, "unique by anchor count", sizes)

    for (_, offsets), (a0, step, witness) in lines.items():
        k, span = len(offsets), offsets[-1]
        assert k in (2, 4)
        stat = groups.setdefault((norm, k), {
            "windows": 0, "wins": 0, "best": {}, "example70": None,
            "ties70": 0
        })
        base = span-69
        pref = [0]
        for j in range(base, 70):
            pref.append(pref[-1] + square(a0+j*step))
        for n in range(max(6, span+1), 71):
            for start in range(span+1-n, 1):
                count = pref[start+n-base]-pref[start-base]
                stat["windows"] += 1
                stat["best"][n] = max(stat["best"].get(n, -1), count)
                if count > bench[n]:
                    stat["wins"] += 1
                    if len(wins) < 5:
                        a = a0+start*step
                        hits = [(i, isqrt(a+i*step)) for i in range(n)
                                if square(a+i*step)]
                        wins.append((n, step, a, hits, bench[n], witness))
                if n == 70:
                    stat["ties70"] += (count == bench[n])
                    a = a0+start*step
                    old = stat["example70"]
                    rank = (-count, step, abs(a), a)
                    if old is None or rank < old[0]:
                        stat["example70"] = (rank, witness, offsets, start)

assert identity is not None
print("identity (anchor minimum, step, offsets, index/root hits):", identity)
print("benchmark N=70 index/root hits:",
      [(i, isqrt(1+24*i)) for i in range(70) if square(1+24*i)])
for group, st in sorted(groups.items()):
    print("norm/anchor count", group, "windows (pairwise deduplication)",
          st["windows"], "wins", st["wins"], "best at N=55,56,57,69,70",
          [st["best"].get(n) for n in (55, 56, 57, 69, 70)],
          "tying windows at 70", st["ties70"])
    print("lengths attaining benchmark:",
          [n for n in sorted(st["best"]) if st["best"][n] == bench[n]])
    (negcount, step, _, a), witness, offsets, start = st["example70"]
    print("best 70 example (count,q,a,witness,anchor offsets,window start):",
          (-negcount, step, a, witness, offsets, start),
          "hits:", [(i, isqrt(a+i*step)) for i in range(70) if square(a+i*step)])
print("winning certificates:", wins)
```
