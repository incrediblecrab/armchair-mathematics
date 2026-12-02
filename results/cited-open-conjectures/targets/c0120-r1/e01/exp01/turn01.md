```python
from collections import Counter
from fractions import Fraction
from functools import cache

T = ((0, 2), (2, 8), (3, 8), (3, 7), (4, 7), (4, 6))
targets = ((1, 6), (2, 5), (1, 5))
zero = (0,) * 6
relations = {}

def crosses(e, f):
    a, b = e
    c, d = f
    return a < c < b < d or c < a < d < b

assert not any(crosses(e, f) for e in targets for f in targets)
print("crossed seed indices:", [[i for i, f in enumerate(T, 1) if crosses(e, f)]
                               for e in targets])

@cache
def p(a, b):
    if b == a + 1 or (a, b) == (0, 8):
        return {zero: 1}
    if (a, b) in T:
        return {tuple(int(e == (a, b)) for e in T): 1}
    k = next(i for i, e in enumerate(T) if crosses((a, b), e))
    h, i, j, l = sorted((a, b, *T[k]))
    relations[a, b] = (T[k], (h, i, j, l))
    out = Counter()
    for P, Q in ((p(h, i), p(j, l)), (p(h, l), p(i, j))):
        for u, c in P.items():
            for v, d in Q.items():
                w = tuple(u[m] + v[m] - int(m == k) for m in range(6))
                out[w] += c * d
    return dict(out)

polys = [p(*e) for e in targets]
print("Ptolemy: target -> (divisor, quadrilateral):", sorted(relations.items()))
print("factor (support size, sum of coefficients):",
      [(len(P), sum(P.values())) for P in polys])

# Translate each factor separately before packing. At most eight summands
# per exponent digit guarantees that adding packed keys never carries.
low = [tuple(min(u[j] for u in P) for j in range(6)) for P in polys]
width = max(u[j] - m[j] for P, m in zip(polys, low) for u in P for j in range(6))
bits = max(1, (8 * width).bit_length())
mask = (1 << bits) - 1
def pack(u):
    return sum(v << (j * bits) for j, v in enumerate(u))
factors = [{pack(tuple(a-b for a, b in zip(u, m))): c for u, c in P.items()}
           for P, m in zip(polys, low)]
sums = [sum(F.values()) for F in factors]

def times(P, F):
    out = {}
    for h, d in F.items():
        for k, c in P.items():
            z = k + h
            out[z] = out.get(z, 0) + c*d
    return out

best = {}
stats = Counter()
valley = None
lc_failure = None

def inspect(P, r, s, t):
    global valley, lc_failure
    degree = r+s+t
    offsets = tuple(r*a+s*b+t*c for a, b, c in zip(*low))
    assert sum(P.values()) == sums[0]**r * sums[1]**s * sums[2]**t
    stats["products"] += 1
    for j in range(6):
        shift = j*bits
        clear = ~(mask << shift)
        lines = {}
        for k, c in P.items():
            lines.setdefault(k & clear, []).append(((k >> shift) & mask, c))
        stats["nonzero slices"] += len(lines)
        for key, entries in lines.items():
            if len(entries) < 2:
                continue
            lo = min(q for q, _ in entries)
            hi = max(q for q, _ in entries)
            seq = [0]*(hi-lo+1)
            for q, c in entries:
                seq[q-lo] = c
            q0 = lo + offsets[j]
            def witness():
                fixed = tuple(((key >> (i*bits)) & mask) + offsets[i]
                              for i in range(6) if i != j)
                return ((r,s,t), j+1, fixed, q0, tuple(seq))
            if 0 in seq:
                stats["slices with gaps"] += 1
            drop = None
            for i in range(1, len(seq)):
                if seq[i] < seq[i-1] and drop is None:
                    drop = i-1
                elif seq[i] > seq[i-1] and drop is not None:
                    stats["slices with valleys"] += 1
                    if valley is None:
                        valley = (witness(), (q0+drop, q0+i-1, q0+i),
                                  (seq[drop], seq[i-1], seq[i]))
                    break
            for i in range(1, len(seq)-1):
                a, b, c = seq[i-1:i+2]
                D = a*c
                if not D:
                    continue
                stats["positive-denominator triples"] += 1
                N = b*b
                if N < D:
                    stats["failed LC inequalities"] += 1
                    if lc_failure is None:
                        lc_failure = (witness(), q0+i, (a,b,c))
                old = best.get(degree)
                if (old is None or N*old[1] < old[0]*D or
                    (N*old[1] == old[0]*D and max(a,b,c) < old[2])):
                    best[degree] = (N, D, max(a,b,c), witness(), q0+i, (a,b,c))

# Cache the common prefix products for each r and (r,s).
R = {0: 1}
for r in range(1, 8):
    R = times(R, factors[0])
    RS = R
    for s in range(1, 9-r):
        RS = times(RS, factors[1])
        P = RS
        for t in range(9-r-s):
            if t:
                P = times(P, factors[2])
            inspect(P, r, s, t)

assert stats["products"] == 84
print("counts:", dict(stats))
print("first valley:", valley, "first LC failure:", lc_failure)
print("witness format: (powers, 1-based direction, other Laurent exponents in T order,"
      " first Laurent index, full slice), center, adjacent triple")
for d in range(2, 9):
    if d not in best:
        print("degree", d, "no positive denominator")
    else:
        N, D, _, w, q, triple = best[d]
        print("degree", d, "minimum", Fraction(N,D), w, q, triple)
print("global minimum:", min(Fraction(v[0],v[1]) for v in best.values()))
```
