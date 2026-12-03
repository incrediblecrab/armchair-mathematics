```python
from collections import defaultdict
from functools import cache
from fractions import Fraction

T = ((1,8), (2,8), (2,7), (3,7), (3,6), (4,6))
D = ((0,4), (5,8), (0,5))
zero = (0,)*6
one = {zero: 1}
unit = [tuple(int(i == j) for i in range(6)) for j in range(6)]

def mul(P, Q):
    R = defaultdict(int)
    for (a,b,c,d,e,f), v in P.items():
        for (g,h,i,j,k,l), w in Q.items():
            R[a+g,b+h,c+i,d+j,e+k,f+l] += v*w
    return dict(R)

def crosses(i, j, u, v):
    return i < u < j < v or u < i < v < j

@cache
def p(i, j):
    if j == i+1 or (i,j) == (0,8):
        return one
    if (i,j) in T:
        return {unit[T.index((i,j))]: 1}
    t = next(t for t,(u,v) in enumerate(T) if crosses(i,j,u,v))
    a,b,c,d = sorted((i,j,*T[t]))
    R = mul(p(a,b), p(c,d))
    for k,v in mul(p(a,d), p(b,c)).items():
        R[k] = R.get(k,0) + v
    return {k[:t]+(k[t]-1,)+k[t+1:]: v for k,v in R.items()}

F = [p(*d) for d in D]
for d,P in zip(D,F):
    print("factor", d, "crosses", [t+1 for t,s in enumerate(T) if crosses(*d,*s)],
          "terms", len(P), "sum", sum(P.values()))

@cache
def power(i, k):
    return one if k == 0 else mul(power(i,k-1), F[i])

stats = {}
degree_best = {}
first_failure = {}

def scan(P, abc, group):
    a,b,c = abc
    assert sum(P.values()) == sum(F[0].values())**a * sum(F[1].values())**b * sum(F[2].values())**c
    s = stats.setdefault(group, dict(products=0, slices=0, positive_triples=0,
                                    gapped_slices=0, lc_failures=0, nonunimodal_slices=0,
                                    best=None, witness=None))
    s["products"] += 1
    bn,bd = 0,1
    witness = None
    for j in range(6):
        lines = defaultdict(dict)
        for k,v in P.items():
            lines[k[:j]+k[j+1:]][k[j]] = v
        s["slices"] += len(lines)
        for fixed,line in lines.items():
            lo,hi = min(line),max(line)
            if lo == hi:
                continue
            vals = [line.get(q,0) for q in range(lo,hi+1)]
            if 0 in vals:
                s["gapped_slices"] += 1
            descending = False
            for u,v in zip(vals,vals[1:]):
                if descending and v > u:
                    s["nonunimodal_slices"] += 1
                    first_failure.setdefault((group,"unimodality"), (abc,j+1,fixed,lo,vals))
                    break
                descending |= u > v
            for offset,(L,C,R) in enumerate(zip(vals,vals[1:],vals[2:]),1):
                n,d = L*R,C*C
                if n > d:
                    s["lc_failures"] += 1
                    first_failure.setdefault((group,"LC"), (abc,j+1,fixed,lo,vals,lo+offset))
                if n and d:
                    s["positive_triples"] += 1
                    if n*bd > bn*d:
                        bn,bd = n,d
                        witness = (abc, j+1, fixed, lo, vals, lo+offset, (L,C,R))
    if witness is not None:
        r = Fraction(bn,bd)
        if s["best"] is None or r > s["best"]:
            s["best"],s["witness"] = r,witness
        key = (group,sum(abc))
        degree_best[key] = max(r,degree_best.get(key,0))

for k in range(1,7):
    scan(power(0,k), (k,0,0), "p04 control")
    scan(power(1,k), (0,k,0), "p58 control")
for a in range(1,6):
    for b in range(1,7-a):
        ab = mul(power(0,a),power(1,b))
        scan(ab, (a,b,0), "mixed c=0")
        if a+b < 6:
            scan(mul(ab,power(2,1)), (a,b,1), "mixed c=1")

print("Witness format: ((a,b,c), direction 1-based, other exponents in T order,"
      " first exponent, full slice, center exponent, (L,C,R))")
for group,s in stats.items():
    print(group, s)
    print("  max LR/C^2 by total degree:",
          [(k,str(degree_best.get((group,k),"--"))) for k in range(1,7)])
print("first failures:", first_failure)
```
