```python
from collections import defaultdict, Counter
from fractions import Fraction
from math import comb
import sympy as sp

x = a, b, c, d, e = sp.symbols("a b c d e")
den = (a*b*d, a*c*e, b*c*d*e)
num = (d*(b+c) + a*(1+b),
       (1+c)*(b+c) + a*e,
       (1+b)*(b*(1+c) + a*e) + c*d*e)

# Independent Ptolemy check, with all boundary edges equal to 1.
p15, p35, p06 = (b+c)/a, (1+b)/d, (1+c)/e
p26 = (a+b*p06)/c
pt = ((p15+p35)/b, (1+p06*p15)/c, (1+p26*p35)/b)
assert all(sp.cancel(D*p-N) == 0 for p, D, N in zip(pt, den, num))
terms = [[(m, int(v)) for m, v in sp.Poly(N, *x).terms()] for N in num]

def multiply(P, factor):
    out = defaultdict(int)
    for (i, j, k, l, m), w in factor:
        for (A, B, C, D, E), v in P.items():
            out[A+i, B+j, C+k, D+l, E+m] += w*v
    return out

stats = {j: Counter() for j in (1, 2)}
by_degree = Counter()
best = {}
first_failure = {}

def scan(P, r, s, t):
    shift = (r+s, r+t, s+t, r+t, s+t)
    assert sum(P.values()) == 4**r * 5**s * 7**t
    assert all(m[0]+m[3]-m[4] == r for m in P)
    for j in (1, 2):
        st = stats[j]
        lines = defaultdict(dict)
        for m, v in P.items():
            lines[m[:j]+m[j+1:]][m[j]] = v
        st["nonzero_slices"] += len(lines)
        fixed_shift = shift[:j]+shift[j+1:]
        for fixed, line in lines.items():
            lo, hi = min(line), max(line)
            seq = [line.get(q, 0) for q in range(lo, hi+1)]
            def certificate():
                return dict(rst=(r,s,t), direction=str(x[j]),
                            fixed_Laurent=tuple(u-v for u,v in zip(fixed,fixed_shift)),
                            first_Laurent_q=lo-shift[j], coefficients=tuple(seq))
            if (r,s,t,j,fixed) == (1,1,1,1,(0,1,1,0)):
                print("collision:", certificate())
                assert (lo-shift[j],seq) == (0,[2,4,2])
            st["max_slice_length"] = max(st["max_slice_length"], len(seq))
            if len(line) != len(seq):
                st["slices_with_gaps"] += 1
            mode = seq.index(max(seq))
            if (any(seq[i] > seq[i+1] for i in range(mode)) or
                any(seq[i] < seq[i+1] for i in range(mode,len(seq)-1))):
                st["nonunimodal_slices"] += 1
                if ("unimodality",j) not in first_failure:
                    first_failure["unimodality",j] = certificate()
            for i, (L,M,R) in enumerate(zip(seq,seq[1:],seq[2:]), 1):
                u, v = M*M, L*R
                if u < v:
                    st["failed_LC_centers"] += 1
                    if ("LC",j) not in first_failure:
                        first_failure["LC",j] = (certificate(),lo+i-shift[j],(L,M,R))
                if u and v:
                    st["positive_triples"] += 1
                    if u == v:
                        st["equal_positive_triples"] += 1
                    key = (r+s+t,j)
                    if key not in best or u*best[key][1] < v*best[key][0]:
                        best[key] = (u,v,certificate(),lo+i-shift[j],(L,M,R))

P_r = {(0,0,0,0,0): 1}
for r in range(1,11):
    P_r = multiply(P_r,terms[0])
    P_rs = P_r
    for s in range(1,12-r):
        P_rs = multiply(P_rs,terms[1])
        P = P_rs
        for t in range(1,13-r-s):
            P = multiply(P,terms[2])
            scan(P,r,s,t)
            by_degree[r+s+t] += 1

assert all(by_degree[n] == comb(n-1,2) for n in range(3,13))
print("products:", sum(by_degree.values()), "by total degree:", sorted(by_degree.items()))
for j in (1,2):
    print("direction", x[j], {k:stats[j][k] for k in
          ("nonzero_slices","positive_triples","failed_LC_centers","slices_with_gaps",
           "nonunimodal_slices","equal_positive_triples","max_slice_length")})
    ratios = [(n,Fraction(*best[n,j][:2])) for n in range(3,13) if (n,j) in best]
    print("minimum middle^2/(left*right) by total degree:", [(n,str(v)) for n,v in ratios])
    n, ratio = min(ratios,key=lambda item:item[1])
    print("tightest positive triple:", ratio, best[n,j][2:])
print("first failures (fixed exponents in seed order with varying coordinate omitted):", first_failure)
```
