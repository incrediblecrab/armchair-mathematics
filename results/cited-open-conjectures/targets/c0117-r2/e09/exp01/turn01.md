```python
import math, sys, time, ctypes.util, importlib.util
from collections import Counter

print("arithmetic backends:",
      {x: bool(importlib.util.find_spec(x)) for x in ("gmpy2", "flint")},
      {x: ctypes.util.find_library(x) for x in ("gmp", "flint")},
      flush=True)
try:
    from gmpy2 import mpz as Z
except ImportError:
    Z = int

def gessel(N, K, short_after, short_N):
    # At width k retain N+K-k terms: the Toda step consumes one term.
    L = N + K
    bins, diffs = [], []
    for s in range(L + 1):
        row = [Z(1)]
        for i in range(1, s + 1):
            row.append(row[-1] * (s + 1 - i) // i)
        bins.append([b*b for b in row])
        diffs.append([(row[i]-row[i-1])**2 for i in range(1, (s+2)//2)])
    old = [Z(1)] + [Z(0)]*L
    cur = [Z(1)]*(L+1)
    fact = [Z(math.factorial(s)) for s in range(L+1)]
    p = [[Z(0), Z(s > 0)] for s in range(N+1)]
    for k in range(2, K+1):
        top = (N if k <= short_after else short_N) + K-k
        new = [Z(1)]
        for s in range(1, top+1):
            if s <= k:
                val = fact[s]
            else:
                # The two symmetric numerator summands combine to
                # (binom(s,i)-binom(s,i-1))^2; the middle term vanishes.
                val = cur[s+1] + sum(b*cur[i]*cur[s+1-i]
                                      for i,b in enumerate(diffs[s],1))
                if k == 2:
                    val -= 1  # M_{s,1}=1; handled generically below instead
                    val += 1  # old is width 0, so no subtraction at k=2
                else:
                    val -= sum(b*new[i]*old[s-i] for i,b in enumerate(bins[s][:-1]))
            new.append(val)
        for s in range(min(top, N)+1):
            p[s].append(new[s]-cur[s])
        old, cur = cur, new
    assert p[8][1:9] == [1,1429,14337,17557,6105,841,49,1]
    assert all(sum(p[s]) == fact[s] for s in range(1,K+1))
    return p

def screen(p, lo, hi, K):
    # h is defined throughout these rectangles (K < lo).
    stats = {kind: Counter() for kind in ("size","width","odds")}
    weakest = {}
    first_bad = {}
    def check(kind,s,k,a,b):
        sign = (1 if a>b else -1 if a<b else 0)
        stats[kind][sign] += 1
        if sign < 0:
            first_bad.setdefault(kind,(s,k))
        if sign > 0:
            # Rounded down only for reporting; sign uses the exact products.
            z = (10**9*(a-b))//b
            if kind not in weakest or z < weakest[kind][0]:
                weakest[kind] = (int(z),s,k)
    for s in range(lo,hi+1):
        x,y = p[s:s+2]
        e = [0]+[y[k]-x[k-1] for k in range(1,K+1)]
        for k in range(1,K+1):
            if s < hi:
                check("size",s,k,(p[s+2][k]-y[k-1])*x[k],e[k]*y[k])
            if k < K:
                check("width",s,k,e[k+1]*x[k],e[k]*x[k+1])
                if s < hi:
                    check("odds",s,k,x[k]*y[k+1],x[k+1]*y[k])
    print("rectangle", (lo,hi,K), "sign counts", {k:dict(v) for k,v in stats.items()},
          "least positive floor(1e9*(L/R-1)),s,k",weakest,
          "first local reversals",first_bad,flush=True)
    return not first_bad

def fallback(p,targets):
    signs = Counter()
    best = None
    for m,n,d in targets:
        A = sum(p[m-1][i]*p[n+1][d-i] for i in range(1,d))
        B = sum(p[m][i]*p[n][d-i] for i in range(1,d))
        signs[(A>B)-(A<B)] += 1
        if best is None or A*best[1]<best[0]*B:
            best = A,B,m,n,d
        if A<B:
            print("COUNTEREXAMPLE (m,n,d,A_hex,B_hex)",m,n,d,hex(A),hex(B),flush=True)
            break
    if best:
        A,B,*loc=best
        print("fallback signs",dict(signs),"minimum",loc,"floor(1e9 D/B)",int(10**9*(A-B)//B))

start = time.monotonic()
p = gessel(602,52,41,146)
print("Gessel rows ready",round(time.monotonic()-start,2),flush=True)
for lo,hi,K,targets in [
    (128,601,41,[(m,m,42) for m in range(129,602)]),
    (143,145,52,[(144,145,d) for d in range(42,54)])]:
    if screen(p,lo,hi,K):
        print("certified requested triples",len(targets),flush=True)
    else:
        fallback(p,targets)
```
