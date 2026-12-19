```python
from collections import defaultdict
from math import factorial
from time import monotonic
try:
    from gmpy2 import mpz as Z
except ImportError:
    Z = int

start = monotonic()
targets = (19, 20)
M = max(targets)
shapes, A = {(): 1}, [[1]]
for m in range(1, M+1):
    nxt = defaultdict(int)
    for p, f in shapes.items():
        for i, v in enumerate(p):
            if i == 0 or p[i-1] > v:
                nxt[p[:i] + (v+1,) + p[i+1:]] += f
        nxt[p+(1,)] += f
    row = [0]*(m+1)
    for p, f in nxt.items():
        row[p[0]] += f*f
    assert sum(row) == factorial(m)
    A.append(row)
    shapes = nxt

starts, stops, caps = defaultdict(list), defaultdict(list), {}
for m in targets:
    spans = defaultdict(list)
    for j in range(2, m):
        S, T, C = A[m-1][j], A[m-1][j-1], A[m][j]
        assert (m-j)*C <= m*m*S
        K = (C-T-1)//S
        for k in range(max(1,7-j), K+1):
            d = j+k
            lo = max(193, m, k, d+49-m)
            hi = max(K, k-1+(C-k*S-1)//T)
            if lo <= hi:
                spans[d].append((lo,hi))
    for d, intervals in sorted(spans.items()):
        merged = []
        for lo,hi in sorted(intervals):
            if merged and lo <= merged[-1][1]+1:
                merged[-1] = merged[-1][0], max(hi,merged[-1][1])
            else:
                merged.append((lo,hi))
        for lo,hi in merged:
            starts[lo].append((m,d))
            stops[hi+1].append((m,d))
        for k in range(1,d):
            caps[k] = max(caps.get(k,0),merged[-1][1]+1)
        print("residual",m,d,merged)

def terms(k):
    R = [{(0,0): 1}, {(0,1): 1}]
    for r in range(1,k-1):
        a = defaultdict(int,R[-2])
        for (s,l),c in R[-1].items():
            a[s+1,l] -= r*c
        R.append({u:c for u,c in a.items() if c})
    dp = {0:{(0,0):1}}
    for i in range(k):
        nxt = {}
        for mask,a in dp.items():
            for j in range(k):
                if mask & (1<<j):
                    continue
                b = nxt.setdefault(mask | (1<<j),defaultdict(int))
                sg = -1 if (mask>>(j+1)).bit_count()%2 else 1
                for (ss,ll),cc in R[abs(i-j)].items():
                    mult = sg*cc
                    for (s,l),c in a.items():
                        b[s+ss,l+ll] += c*mult
        dp = {mask:{u:c for u,c in a.items() if c} for mask,a in nxt.items()}
    out = []
    for (s,l),c in dp[(1<<k)-1].items():
        assert (s-l)%2 == 0
        out.append(((s-l)//2,l,c))
    return out

def column(k):
    if k == 1:
        while True:
            yield 1
    if k == 2:
        u, n = Z(1), 0
        while True:
            yield u
            u = u*(4*n+2)//(n+2)
            n += 1
    ts = terms(k)
    lo = min(0,min(t for t,l,c in ts))
    hi = max(0,max(t for t,l,c in ts))
    qlo = min(0,min(t+l for t,l,c in ts))
    qhi = max(0,max(t+l for t,l,c in ts))
    def factors(n,a,b):
        out = [1]*(b-a+1)
        for i in range(b-1,a-1,-1):
            out[i-a] = out[i+1-a]*(n+i+1)
        return out
    i, n, buf = -1, 0, {}
    while True:
        while i < n+hi:
            i += 1
            if i == 0:
                p = [Z(factorial(l)) for l in range(k+1)]
            else:
                old = p
                p = [k*old[1]]
                for l in range(1,k):
                    p.append(l*p[-1] + old[l+1]*((k-l)*i)//(i+l))
                p.append(k*p[-1])
            buf[i] = p
        f,g = factors(n,lo,hi),factors(n,qlo,qhi)
        num = sum(buf[n+t][l]*(c*f[t-lo]*g[t+l-qlo])
                  for t,l,c in ts if n+t >= 0)
        u,r = divmod(num,f[-lo]*g[-qlo])
        assert r == 0
        yield u
        buf.pop(n+lo,None)
        n += 1

cols = [None]+[column(k) for k in range(1,max(caps)+1)]
stats = {m:[0,0,None] for m in targets}
active = set()
prev = None
print("integer backend",Z.__module__,"width caps",caps,flush=True)
for s in range(max(caps.values())+1):
    row = [0]*len(cols)
    u0 = int(s == 0)
    for k in range(1,len(cols)):
        if s > caps[k]:
            break
        u = next(cols[k])
        row[k],u0 = u-u0,u
        if 1 <= s <= M:
            assert row[k] == (A[s][k] if k <= s else 0)
    n = s-1
    active.difference_update(stops.get(n,()))
    active.update(starts.get(n,()))
    for m,d in active:
        R = sum(A[m][j]*prev[d-j] for j in range(1,min(d,m+1)))
        D = sum(A[m-1][j]*row[d-j] for j in range(1,min(d,m)))-R
        if D < 0:
            import sys
            sys.set_int_max_str_digits(0)
            print("COUNTEREXAMPLE",m,n,d,"D =",D,flush=True)
            raise SystemExit
        rec = stats[m]
        rec[int(D == 0)] += 1
        score = (int(10**9*D//R),n,d)
        if rec[2] is None or score < rec[2]:
            rec[2] = score
        if (m,n,d) == (20,193,7):
            print("anchor (m,n,d) =", (m,n,d), "D =",D,flush=True)
    prev = row
print("m positives zeros minimum_(floor(1e9*D/R),n,d)")
for m in targets:
    print(m,*stats[m])
print("seconds",round(monotonic()-start,2))
```
