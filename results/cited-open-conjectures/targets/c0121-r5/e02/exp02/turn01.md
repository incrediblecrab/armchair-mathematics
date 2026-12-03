```python
from collections import Counter, defaultdict
from fractions import Fraction
from operator import add
import sympy as sp

X = a, b, c, u, v, w = sp.symbols("a b c u v w")
names = ("p02", "p35", "p68", "p03", "p36", "p06")
p13, p46 = (1 + u)/a, (1 + v)/b
p16 = (v + w*p13)/u
p14 = (p13*p46 + p16)/v
den = (1, 1, 0, 1, 1, 0)
num = sp.Poly(sp.cancel(a*b*u*v*p14), *X)
F = [{tuple(i-j for i, j in zip(e, den)): int(k) for e, k in num.terms()}]
for _ in range(2):
    F.append({(e[2], e[0], e[1], e[5], e[3], e[4]): k
              for e, k in F[-1].items()})
print("p14 numerator over abuv:", num.as_expr())

def expand(powers):
    P = {(0,)*6: 1}
    for terms, power in zip(F, powers):
        for _ in range(power):
            Q = defaultdict(int)
            for x, m in P.items():
                for y, n in terms.items():
                    Q[tuple(map(add, x, y))] += m*n
            P = Q
    assert sum(P.values()) == 7**sum(powers)
    return P

def scan(powers, stats, best):
    P = expand(powers)
    hits = {}
    stats["products"] += 1
    for j in range(6):
        lines = defaultdict(dict)
        for e, k in P.items():
            lines[e[:j] + e[j+1:]][e[j]] = k
        stats["nonzero_slices"] += len(lines)
        for fixed, line in lines.items():
            lo, hi = min(line), max(line)
            row = tuple(line.get(q, 0) for q in range(lo, hi+1))
            alpha = fixed[:j] + ("q",) + fixed[j:]
            desc = (powers, names[j], alpha, lo, row)
            if 0 in row:
                stats["gapped_slices"] += 1
                hits.setdefault("gap", desc)
            mode = row.index(max(row))
            if (any(row[i] > row[i+1] for i in range(mode)) or
                any(row[i] < row[i+1] for i in range(mode, len(row)-1))):
                stats["nonunimodal_slices"] += 1
                hits.setdefault("nonunimodal", desc)
            for i in range(1, len(row)-1):
                L, C, R = row[i-1:i+2]
                if not L*R:
                    continue
                D = C*C-L*R
                if D < 0:
                    stats["negative_defects"] += 1
                    hits.setdefault("negative_defect", (desc, lo+i, (L,C,R), D))
                if C:
                    stats["positive_triples"] += 1
                    stats["equalities_positive"] += int(D == 0)
                    key = "peripheral" if j < 3 else "central"
                    old = best.get(key)
                    if old is None or L*R*old[1] > C*C*old[0]:
                        best[key] = (L*R, C*C, desc, lo+i, (L,C,R))
    return hits

def rotations(t):
    return (t, t[1:]+t[:1], t[2:]+t[:2])

totals = Counter()
overall = {}
controls = set()
for d in range(3, 8):
    stats, best = Counter(), {}
    reps = [(r,s,d-r-s) for r in range(1,d-1) for s in range(1,d-r)
            if (r,s,d-r-s) == min(rotations((r,s,d-r-s)))]
    for t in reps:
        hits = scan(t, stats, best)
        if hits:
            print("HIT:", hits)
            controls.update(t[:j]+(0,)+t[j+1:] for j in range(3))
    totals.update(stats)
    print("degree", d, "representatives", reps, "counts", dict(stats),
          "max LR/C^2", {k: str(Fraction(x[0],x[1])) for k,x in best.items()})
    for k,x in best.items():
        if k not in overall or x[0]*overall[k][1] > x[1]*overall[k][0]:
            overall[k] = x

assert totals["products"] == 13
print("TOTAL", dict(totals))
for k,(lr,cc,desc,q,triple) in overall.items():
    print("closest", k, Fraction(lr,cc), "(powers,direction,alpha,lo,row) =",
          desc, "center q =", q, "triple =", triple)
for t in sorted(controls):
    stats = Counter()
    hits = scan(t, stats, {})
    print("DROP-ONE CONTROL", t, "counts", dict(stats), "hits", hits)
```
