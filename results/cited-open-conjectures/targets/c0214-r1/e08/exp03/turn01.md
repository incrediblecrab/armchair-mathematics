```python
from math import comb, factorial, gcd, prod
from fractions import Fraction as Q
from functools import reduce

def diagonal_sum(f, g, d, t):
    # Shift the d free labels to distinct x in [0,M]. The summand is
    # Vandermonde(x) times a product of identical one-point weights.
    M = t + d - 2
    moments = [0] * d
    pairs = {(i, j): 0 for j in range(d) for i in range(j)}
    for x in range(M + 1):
        w = comb(x + f, f) * comb(M - x + g, g)
        v = [w * x**i for i in range(d)]
        for i, j in pairs:
            pairs[i, j] += moments[i]*v[j] - moments[j]*v[i]
        for i in range(d):
            moments[i] += v[i]
    if d == 2:
        return pairs[0, 1]
    if d == 3:
        return pairs[0, 1]*moments[2] - pairs[0, 2]*moments[1] + moments[0]*pairs[1, 2]
    return pairs[0, 1]*pairs[2, 3] - pairs[0, 2]*pairs[1, 3] + pairs[0, 3]*pairs[1, 2]

def linear_factor(a, b):
    # Ascending coefficients, multiply by (t+b).
    return [b*a[0]] + [a[i-1] + b*a[i] for i in range(1, len(a))] + [a[-1]]

def interpolate(v):
    D = len(v) - 1
    facts = [factorial(i) for i in range(D+1)]
    delta = []
    while v:
        delta.append(v[0])
        v = [y-x for x, y in zip(v, v[1:])]
    a = [delta[D]]
    for k in reversed(range(D)):
        a = linear_factor(a, -k)
        a[0] += delta[k] * (facts[D] // facts[k])
    return a  # D! times the polynomial through the samples

def evaluate(a, t):
    v = 0
    for c in reversed(a):
        v = t*v+c
    return v

def compact_H(a, h):
    # H(1)=1, so a primitive residual and root list encode all H(s) exactly.
    roots = []
    for k in range(h):
        mult = 0
        while len(a) > 1:
            b = [a[-1]]
            for c in a[-2:0:-1]:
                b.append(c-k*b[-1])
            if a[0] != k*b[-1]:
                break
            a = b[::-1]
            mult += 1
        if mult:
            roots.append((k, mult))
    u = reduce(gcd, a)
    return roots, [v//u for v in a]

def run(f, g, d):
    N = f+g+d
    D = d*(f+g) + d*(d+1)//2
    offsets = [j-i-1 for i in range(1,f+1) for j in range(f+d+1,N+1)]
    v = [diagonal_sum(f,g,d,t) for t in range(D+2)]
    base = prod(comb(k+f, f)*comb(d-1-k+g, g)*factorial(k) for k in range(d))
    assert v[0] == 0 and v[1] == base
    a = interpolate(v[:-1])
    assert evaluate(a,D+1) == factorial(D)*v[-1]
    A0 = Q(prod(offsets), prod(k+1 for k in offsets))
    L = A0 * sum((-1)**(s-1)*Q(comb(D,s)*v[s], base*s) for s in range(1,D+1))
    b = a[:]
    for k in offsets:
        b = linear_factor(b,k)
    scale = factorial(D)*base*prod(k+1 for k in offsets)
    assert b[0] == 0 and Q(b[1],scale) == L and sum(b) == scale
    neg = [i for i,x in enumerate(b) if x < 0]
    if neg:
        print("NEGATIVE", (f,g,d), [(i,str(Q(b[i],scale))) for i in neg],
              "H values", [str(Q(x,base)) for x in v[1:-1]], flush=True)
    return dict(L=L, pos=sum(x>0 for x in b[1:]), degree=len(b)-1,
                H=[Q(x,base) for x in v[:5]], A0=A0, a=a, h=N+d-1)

start = (4,9,3)
grid = [start] + [(f,g,d) for f in range(1,10) for g in range(f+1,11)
                  for d in (2,3,4) if f+g+d >= 11 and (f,g,d) != start]
R = {}
for p in grid:
    R[p] = run(*p)
    if p == start:
        r = R[p]
        print("START", p, "degree", r["degree"], "A(0)", r["A0"], "L", r["L"],
              "H(0..4)", list(map(str,r["H"])), flush=True)
        print("START H certificate: (shift,multiplicity), primitive residual ascending",
              compact_H(r["a"],r["h"]), flush=True)

for name, group in (("main", [p for p in R if p[0]>=3]),
                    ("thin", [p for p in R if p[0]<=2])):
    print(name, "shapes", len(group), "positive coefficients", sum(R[p]["pos"] for p in group),
          "out of", sum(R[p]["degree"] for p in group))
    for d in (2,3,4):
        S = [p for p in group if p[2]==d]
        lo = min(S,key=lambda p:R[p]["L"])
        hi = max(S,key=lambda p:R[p]["L"])
        print(" d", d, "count", len(S), "min", lo, R[lo]["L"], "max", hi, R[hi]["L"],
              "H(1..3) at min", list(map(str,R[lo]["H"][1:4])))

for step in ((1,0,0),(0,1,0),(0,0,1),(1,-1,0)):
    edges = [(p,q) for p in R if (q:=tuple(i+j for i,j in zip(p,step))) in R]
    print("step", step, "L decreases/equal/increases",
          [sum(((R[q]["L"]>R[p]["L"])-(R[q]["L"]<R[p]["L"]))==sign for p,q in edges)
           for sign in (-1,0,1)])
```
