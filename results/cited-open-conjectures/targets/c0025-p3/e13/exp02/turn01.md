```python
from fractions import Fraction
from math import lcm, factorial, prod
from collections import Counter
from functools import cache

target = Fraction(89, 325)
V = 64
scale = lcm(*range(1, V * V + 1))
unit = [0] + [scale // k for k in range(1, V * V + 1)]

def screen(u, v):
    n = u * v
    allowed = {i*j for i in range(u//2 + 1, u + 1)
               for j in range(n//(2*i) + 1, v + 1)}
    missed = [k for k in range(n//2 + 1, n + 1) if k not in allowed]
    assert n not in missed and n-1 in missed
    mass = sum(unit[k] for k in missed) + (1 if n % 2 == 0 else -1)*unit[n-1]
    return mass

rows = sorted((screen(u,v), u,v) for v in range(4,V) for u in range(2,v+1))
weak = [(u,v) for m,u,v in rows if 325*m < 89*scale]
print("unordered parameter pairs:", len(rows), "below threshold by long cycles alone:", weak)
print("lowest long-cycle certificates:", [(u,v,str(Fraction(m,scale))) for m,u,v in rows[:8]])

@cache
def parts(n, least=1):
    if n == 0:
        return ((),)
    return tuple((i,)+p for i in range(least,n+1) for p in parts(n-i,i))

def exact(a,b):
    n = a*b
    @cache
    def packets(r):
        return tuple(tuple(r*i for i in p) for p in parts(a))
    hit = [{()}]
    for j in range(1,b+1):
        hit.append({tuple(sorted(old+new)) for r in range(1,j+1)
                    for old in hit[j-r] for new in packets(r)})
    total = factorial(n)//2
    D = count = check = 0
    missed_types = []
    for p in parts(n):
        if (n-len(p)) % 2:
            continue
        z = prod(i**m * factorial(m) for i,m in Counter(p).items())
        size = factorial(n)//z
        check += size
        if p not in hit[b]:
            D += size
            count += 1
            missed_types.append(p)
    assert check == total
    return Fraction(D,total), D, total, count

todo = {(a,b) for b in range(4,19) for a in range(2,37//b+1)}
for u,v in weak:
    if u*v <= 50:
        todo.add((u,v))
        if u >= 4:
            todo.add((v,u))
full = {pair: exact(*pair) for pair in sorted(todo)}
print("full sums:", len(full), "minimum:", min((t[0],p) for p,t in full.items()))
for (a,b), (delta,D,G,c) in full.items():
    if tuple(sorted((a,b))) in weak or (a,b) in {(2,4),(3,4),(4,4),(4,5),(5,4)}:
        print("a,b =", a,b, "D =",D, "|G| =",G, "delta =",delta, "missed even types =",c)
assert all(delta >= target for delta,*_ in full.values())
```

