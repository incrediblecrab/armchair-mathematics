```python
from collections import Counter
from itertools import combinations
from math import isqrt
import sympy as S

# Compare defects at fixed (k,s). The spectrum is already pinned, so
# compare R directly. Count incident pairs by their base endpoint type.
T = 1 << 44
def randic(k, s, t=0, a=0, b=0):
    p = k-s
    terms = Counter()
    def vertex(copies, *classes):
        if not copies:
            return
        classes = [(h,n) for h,n in classes if n]
        assert copies > 0 and all(h > 0 and n > 0 for h,n in classes)
        for h,n in classes:
            if n > 1:
                terms[h*h] += copies*n*(n-1)//2
        for (h,n),(j,m) in combinations(classes,2):
            terms[h*j] += copies*n*m
    if t:
        vertex(2, (k-1,p), (k,s-t-1), (k+1,t), (k+t,1))
        vertex(s-t-1, (k,2))
        vertex(1, (k+t,2), (t+3,t))
        vertex(t, (k+1,2), (t+3,1))
    else:
        vertex(s, (k,2))
        for i,j in ((a,b),(b,a)):
            vertex(1, (k,s+j-1), (k-1,p-j), (k+i-1,1))
            vertex(1, (k+i-1,1), (i+j,1), (i+1,i-1))
            vertex(i-1, (k,1), (i+1,1))
    lo = hi = 0
    for v,n in terms.items():
        w = isqrt(T*T//v)
        lo += n*w
        hi += n*(w+(v*w*w != T*T))
    return lo,hi

# Multi-edge shared defect has new-new contribution t(t-1)/(2(t+3));
# private defect has >= (a-1)/4, a>=b. New-old gains pay old-old losses.
# Single-edge gains before old-old losses: 2/sqrt(k+1), sqrt(2/k).
# These leave only the following finite comparisons within each kind.
counts = Counter()
mins = {}
exceptions = []
def compare(kind, par, candidate, reference):
    margin = candidate[0]-reference[1]
    counts[kind] += 1
    if kind not in mins or margin < mins[kind][0]:
        mins[kind] = (margin,par)
    if margin <= 0:
        exceptions.append((kind,par,margin))

for k in range(2,100):
    for s in range(k+1):
        p = k-s
        if s >= 3:
            ref = randic(k,s,t=1)
            for t in range(2,s):
                # If this lower bound exceeds the single-edge gain, done.
                if (t*(t-1))**2*(k+1) >= 16*(t+3)**2:
                    break
                compare("shared vs single shared",(k,s,t),randic(k,s,t=t),ref)
        if p >= 2:
            ref = randic(k,s,a=1,b=1)
            for a in range(2,p+1):
                if (a-1)**2*k >= 32:
                    break
                for b in range(1,a+1):
                    compare("private vs single private",(k,s,a,b),
                            randic(k,s,a=a,b=b),ref)
        if 2 <= s < k and k < 50:
            compare("single shared vs single private",(k,s),
                    randic(k,s,t=1),randic(k,s,a=1,b=1))
print("exact fixed-(k,s) comparisons:",dict(counts))
print("least certified differences, denominator",T,":",mins)
print("exceptions:",exceptions[:15],"total",len(exceptions))

# Single-defect cost increases with s. u,v,w denote respectively
# 1/sqrt(k-1), 1/sqrt(k), 1/sqrt(k+1). These formulas subtract
# exactly the weights lost at old spoke vertices when their degrees rise.
k,s,u,v,w = S.symbols("k s u v w")
private_gain = S.sqrt(2)*v-2*(u-v)*((k-s-1)*u+s*v)
shared_gain = 2*w-4*(v*v-w*w)-4*(v-w)*((s-2)*v+(k-s)*u)
for kind,expr in (("private",private_gain),("shared",shared_gain)):
    print("single-edge R gain increment s -> s+1:",kind,
          S.factor(expr.subs(s,s+1)-expr))
print("baseline loss increment coefficient:",
      S.expand((s+1)*(k-s-1)-s*(k-s)))
```
