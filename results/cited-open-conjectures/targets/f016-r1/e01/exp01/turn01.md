```python
from itertools import product
from collections import Counter

# Classes: 1, r^2, r, s, rs; s fixes two opposite square vertices.
sizes = (1, 1, 2, 2, 2)
chars = {
    "epsilon": (1, 1, 1, -1, -1),
    "trivial": (1, 1, 1, 1, 1),
    "r_sign": (1, 1, -1, 1, -1),
    "r_sign*epsilon": (1, 1, -1, -1, 1),
    "standard": (2, -2, 0, 0, 0),
}

def multiplicity(traces, chi):
    n = sum(w*x*y for w, x, y in zip(sizes, traces, chi))
    m, rem = divmod(n, 8)
    assert rem == 0
    return m

def trace_polynomial(cycles):
    d = sum(cycles)
    bracket = [1] + [sum(l for l in cycles if j % l == 0)
                     for j in (1, 2, 3)] + [d-1]
    p = bracket[:]
    for l in cycles:
        new = [0] * (len(p) + 3*l)
        for k, v in enumerate(p):
            for shift in (0, l, 2*l, 3*l):
                new[k+shift] += v
        p = new
    assert len(p) == 3*d+5

    # Independent Definition 2.24 check: a fixed weak composition uses
    # one variable of weight l per cycle; the interval gives m+1 choices.
    L = [1] + [0] * (len(p)+3)
    for l in cycles:
        for m in range(l, len(L)):
            L[m] += L[m-l]
    L = [(m+1)*v for m, v in enumerate(L)]
    for shift in [4] + [4*l for l in cycles]:
        for m in range(len(L)-1, shift-1, -1):
            L[m] -= L[m-shift]
    assert L == p + [0]*4
    return bracket, p

counts = {name: Counter() for name in chars}
eps_above4 = Counter()
eps_zero_offsets = Counter()
least_positive = None
negative = []
bracket_values = []
cases = 0

for a, b, c in product(range(4), range(4), range(1, 4)):
    d = 4*a + 4*b + 8*c
    cycles = ([1]*d, [2]*(d//2), [4]*(d//4),
              [1]*(2*a) + [2]*(a+2*b+4*c),
              [1]*(2*b) + [2]*(2*a+b+4*c))
    brackets, polys = zip(*(trace_polynomial(C) for C in cycles))
    bad = multiplicity([p[2] for p in brackets], chars["epsilon"])
    assert bad == -a-b-2*c
    bracket_values.append(bad)
    cases += 1
    for k, traces in enumerate(zip(*polys)):
        for name, chi in chars.items():
            m = multiplicity(traces, chi)
            sign = "negative" if m < 0 else "positive" if m > 0 else "zero"
            counts[name][sign] += 1
            if m < 0:
                negative.append(((a,b,c), k, name, traces, m))
            if name == "epsilon" and k > 4:
                eps_above4[sign] += 1
                if m == 0:
                    eps_zero_offsets[3*d+4-k] += 1
                if m > 0 and (least_positive is None or m < least_positive[0]):
                    least_positive = (m, (a,b,c), k, traces)
            if name == "epsilon" and (a,b,c) == (0,0,1) and k in (2,5):
                print("regular orbit: k, traces, epsilon =", k, traces, m)

print("cases, total multiplicities:", cases, sum(x.total() for x in counts.values()))
print("counts by irrep:", {n: dict(x) for n,x in counts.items()})
print("bracket q^2 epsilon range:", min(bracket_values), max(bracket_values))
print("epsilon for k>4:", dict(eps_above4))
print("epsilon zeros for k>4 by distance below top:", dict(eps_zero_offsets))
print("least positive epsilon for k>4 (m, triple, k, traces):", least_positive)
print("negative count and first certificate:", len(negative), negative[:1])
```
