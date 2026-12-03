```python
from fractions import Fraction as F
from collections import Counter
from itertools import count
from math import floor, ceil

def tree(n, r, b):
    # Breadth-first labels: r children at the root, then b per parent.
    p = [-1] + [0 if i <= r else 1 + (i-r-1)//b for i in range(1, n)]
    depth = [0]*n
    degree = [0]*n
    for i in range(1, n):
        depth[i] = depth[p[i]] + 1
        degree[i] += 1
        degree[p[i]] += 1
    return p, depth, degree

def bounds(G):
    p, depth, _ = G
    n = len(p)
    x = [1]*n
    while True:
        s = x.copy()
        for i in range(n-1, 0, -1):
            s[p[i]] += s[i]
        y = [0]*n
        y[0] = sum(a*b for a, b in zip(depth, x))
        for i in range(1, n):
            y[i] = y[p[i]] + s[0] - 2*s[i]
        ratios = [F(a,b) for a,b in set(zip(y,x))]
        yield min(ratios), max(ratios)
        x = y

def outward(lo, hi, scale):
    return floor(scale*lo), ceil(scale*hi)

results = {}
early = []
print("Delta d h n | first separating exponent k (x=D^k 1) | "
      "1000*(rho_T-rho_C) interval | 10^6*(rho_T/rho_C-1) interval")
for D in range(3, 8):
    b = D-1
    for d in range(2, D):
        for h in range(3, 6):
            key = D,d,h
            n = 1 + d*sum(b**j for j in range(h))
            C, T = tree(n,D,b), tree(n,d,b)
            degrees = Counter(T[2])
            assert degrees == Counter(C[2]) and max(degrees) == D and degrees[d] == 1
            assert {z for z,g in zip(T[1],T[2]) if g == 1} == {h}
            first = None
            for k, (cb,tb) in enumerate(zip(bounds(C), bounds(T))):
                lc, uc = cb
                lt, ut = tb
                lo, hi = lt-uc, ut-lc
                if key == (3,2,3) and k == 1:
                    assert (uc,lt) == (F(1490,30),F(2866,57))
                if first is None and (lo > 0 or hi < 0):
                    first = k
                    early.append((key,k,lo,hi))
                    if hi < 0:
                        print("COUNTEREXAMPLE:",key,"n =",n,"k =",k,
                              "U(T) =",ut,"< L(C) =",lc)
                if first is not None and hi-lo < F(1,100000):
                    break
                if k == 80:
                    raise RuntimeError(("unresolved",key,lo,hi))
            rl, ru = lt/uc-1, ut/lc-1
            results[key] = lo,hi,rl,ru
            print(*key,n,"|",first,"|",outward(lo,hi,1000),"|",outward(rl,ru,10**6))

print("First separating exponent counts:", sorted(Counter(e[1] for e in early).items()))
print("Strictly positive gaps:",sum(v[0]>0 for v in results.values()),"/",len(results))
key,k,lo,hi = min(early,key=lambda e:e[2])
print("Minimum L(T)-U(C) using each pair's first separating exponent:",lo,"at",key,"k =",k)
for j,name in [(0,"absolute gap"),(2,"relative gap")]:
    trends = Counter()
    for D in range(3,8):
        for d in range(2,D):
            a,b,c = (results[D,d,h] for h in range(3,6))
            trends["increasing" if a[j+1]<b[j] and b[j+1]<c[j]
                   else "decreasing" if c[j+1]<b[j] and b[j+1]<a[j]
                   else "other"] += 1
    winner = min(results,key=lambda key:results[key][j+1])
    unique = all(results[winner][j+1]<v[j] for key,v in results.items() if key!=winner)
    print(name,"depth trends:",dict(trends),"minimum at",winner,"certified unique:",unique)
```
