```python
from collections import defaultdict
from math import factorial
from time import monotonic

M = 18
start = monotonic()

def short_rows(M):
    shapes, rows = {(): 1}, [[1]]
    for s in range(1, M + 1):
        nxt = defaultdict(int)
        for p, f in shapes.items():
            for i, v in enumerate(p):
                if i == 0 or p[i-1] > v:
                    nxt[p[:i] + (v+1,) + p[i+1:]] += f
            nxt[p+(1,)] += f
        row = [0]*(s+1)
        for p, f in nxt.items():
            row[p[0]] += f*f
        assert sum(row) == factorial(s)
        rows.append(row)
        shapes = nxt
    return rows

A = short_rows(M)
events = defaultdict(list)
caps = defaultdict(lambda: M)
for m in range(3, M+1):
    by_d = defaultdict(set)
    for j in range(2, m):
        S, T, C = A[m-1][j], A[m-1][j-1], A[m][j]
        assert (m-j)*C <= m*m*S
        K = (C-T-1)//S
        for k in range(max(1, 7-j), K+1):
            d = j+k
            hi = max(K, k-1+(C-k*S-1)//T)
            lo = max(193, m, k, d+49-m)
            by_d[d].update(range(lo, hi+1))
    for d, ns in by_d.items():
        if ns:
            for k in range(1, d):
                caps[k] = max(caps[k], max(ns)+1)
            for n in ns:
                events[n].append((m,d))

# Gessel determinant specialized to two formal Bessel generators.
# With v=1/z, y=I_1(2z)/I_0(2z), R_r=I_r(2z)/I_0(2z)
# satisfies R_0=1, R_1=y, R_{r+1}=R_{r-1}-r*v*R_r.
def determinant_terms(k):
    R = [{(0,0): 1}, {(0,1): 1}]
    for r in range(1, k-1):
        a = defaultdict(int, R[-2])
        for (s,l), c in R[-1].items():
            a[s+1,l] -= r*c
        R.append({u:c for u,c in a.items() if c})
    dp = {0: {(0,0):1}}
    for i in range(k):
        nxt = {}
        for mask, a in dp.items():
            for j in range(k):
                if not mask >> j & 1:
                    b = nxt.setdefault(mask | (1<<j), defaultdict(int))
                    sg = -1 if (mask >> (j+1)).bit_count() % 2 else 1
                    for (s,l), c in a.items():
                        for (ss,ll), cc in R[abs(i-j)].items():
                            b[s+ss,l+ll] += sg*c*cc
        dp = {mask:{u:c for u,c in a.items() if c} for mask,a in nxt.items()}
    terms = []
    for (s,l), c in dp[(1<<k)-1].items():
        assert (s-l)%2 == 0
        terms.append(((s-l)//2, l, c))
    return terms

# Put x=z^2, F=I_0(2z), B=I_1(2z)/z. Then F'=B, xB'=F-B.
# p_l(i)=i!(i+l)![x^i]F^(k-l)B^l is integral (a sum of products
# of two multinomials). Differentiation gives the update below.
def gessel_column(k):
    terms = determinant_terms(k)
    lo = min(0, min(t for t,l,c in terms))
    hi = max(0, max(t for t,l,c in terms))
    qlo = min(0, min(t+l for t,l,c in terms))
    qhi = max(0, max(t+l for t,l,c in terms))
    def factors(n, a, b):
        out = [1]*(b-a+1)
        for i in range(b-1, a-1, -1):
            out[i-a] = out[i+1-a]*(n+i+1)
        return out
    i, n, buf = -1, 0, {}
    while True:
        while i < n+hi:
            i += 1
            if i == 0:
                p = [factorial(l) for l in range(k+1)]
            else:
                old = p
                p = [k*old[1]]
                for l in range(1,k):
                    p.append(l*p[-1] + ((k-l)*i*old[l+1])//(i+l))
                p.append(k*p[-1])
            buf[i] = p
        f, g = factors(n,lo,hi), factors(n,qlo,qhi)
        num = sum(buf[n+t][l]*(c*f[t-lo]*g[t+l-qlo])
                  for t,l,c in terms if n+t >= 0)
        u, rem = divmod(num, f[-lo]*g[-qlo])
        assert rem == 0
        yield u
        buf.pop(n+lo,None)
        n += 1

cols = {k:gessel_column(k) for k in caps}
width = max(cols)
stats = {m:[0,0,0,None] for m in range(3,M+1)}
last = max(events)
prev = None
for s in range(last+2):
    row = [0]*(width+1)
    u0 = int(s == 0)
    for k in range(1, width+1):
        if s > caps[k]:
            break
        u = next(cols[k])
        row[k] = u-u0
        u0 = u
        if 1 <= s <= M:
            assert row[k] == (A[s][k] if k <= s else 0)
    n = s-1
    for m,d in events.get(n,()):
        L = sum(A[m-1][j]*row[d-j] for j in range(1,min(m-1,d-1)+1))
        R = sum(A[m][j]*prev[d-j] for j in range(1,min(m,d-1)+1))
        D = L-R
        rec = stats[m]
        rec[0 if D>0 else 1 if D==0 else 2] += 1
        score = (10**9*D//R,n,d)
        if rec[3] is None or score < rec[3]:
            rec[3] = score
        if D < 0:
            print("COUNTEREXAMPLE",m,n,d,"D =",D,flush=True)
            raise SystemExit
    prev = row
print("m positives zeros negatives (min_floor_1e9_D/R,n,d)")
for m,rec in stats.items():
    print(m,*rec)
print("largest n convolved =",last,"total =",sum(r[0]+r[1]+r[2] for r in stats.values()),
      "seconds =",round(monotonic()-start,2))
```
