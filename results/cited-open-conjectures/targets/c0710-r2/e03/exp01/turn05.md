```python
from itertools import combinations
from collections import defaultdict, Counter
from math import gcd, isqrt

H, B = 18, 10000
def square(n):
    return n >= 0 and isqrt(n)**2 == n

def reflect(t):
    return tuple(t[-1] - x for x in reversed(t))

# Record (a,q) in canonical offset coordinates; q can become negative
# under reflection. This is a bounded point search, not a classification.
points = defaultdict(set)
for q in range(1, B + 1):
    starts = set()
    # Among five squares in span <=18, a consecutive gap d is <=4.
    for d in range(1, 5):
        n = d*q
        for f in range(1, isqrt(n) + 1):
            if n % f:
                continue
            g = n // f
            if (g-f) % 2:
                continue
            u = (g-f)//2
            if gcd(u, q) != 1:
                continue
            for e in range(min(H-d, u*u//q) + 1):
                a = u*u-e*q
                if square(a):
                    starts.add(a)
    for a in starts:
        others = [j for j in range(1, H+1) if square(a+j*q)]
        for c in combinations(others, 4):
            if gcd(*c) != 1:
                continue
            t = (0, *c)
            r = reflect(t)
            p = min(t, r)
            if t == p:
                points[p].add((a,q))
            if r == p:
                points[p].add((a+t[-1]*q,-q))

print("Primitive |q| <=", B, "classes with points:", len(points),
      "oriented points:", sum(map(len, points.values())))
print("Classes by span:", sorted(Counter(p[-1] for p in points).items()))
print("Points for the five short classes of the turn-2 witness:")
for p in [(0,1,2,5,18),(0,1,4,17,18),(0,1,5,10,18),
          (0,1,7,15,18),(0,1,9,14,18)]:
    print(p, sorted(points.get(p, ())))

# Embed the pattern as b+d*p. Clearing the rational square
# denominator by d^2 gives integer start d^2*a-b*d*q, step d*q.
# Negative embedding slopes give the same counts by window reversal.
hist = Counter()
best = -1
for p, sols in points.items():
    for a,q in sols:
        assert all(square(a+i*q) for i in p)
        for d in range(1, 56//p[-1] + 1):
            # Cache square tests for all placements of this dilation.
            last_b = 56-d*p[-1]
            sq = [square(d*d*a + j*d*q) for j in range(-last_b,57)]
            count = sum(sq[last_b:last_b+57])
            for b in range(last_b+1):
                if b:
                    lo = last_b-b
                    count += sq[lo] - sq[lo+57]
                hist[count] += 1
                if count > best:
                    best = count
                    A, Q = d*d*a-b*d*q, d*q
                    hits = [(i,isqrt(A+i*Q)) for i in range(57) if square(A+i*Q)]
                    assert len(hits) == best
                    cert = (p,a,q,b,d,A,Q,hits)
print("All placement counts (including zero):", sorted(hist.items()))
print("Maximum:", best, "certificate (pattern,a,q,b,d,A,Q,index/root pairs):", cert)
```
