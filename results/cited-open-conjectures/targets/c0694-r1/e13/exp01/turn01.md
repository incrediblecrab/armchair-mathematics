```python
from math import factorial, prod, comb
from fractions import Fraction as F
from collections import Counter

n = 64
fac = [factorial(i) for i in range(n+1)]
d = comb(n, 2)
c3 = 2*comb(n, 3)
target = -F(c3, d-1)

def partitions(s, hi):
    if not s:
        yield ()
    else:
        for a in range(min(s,hi), 0, -1):
            for tail in partitions(s-a,a):
                yield (a,)+tail

def transpose(p):
    return tuple(sum(a >= j for a in p) for j in range(1,p[0]+1))

def dim(p):
    b = [v+len(p)-1-i for i,v in enumerate(p)]
    return fac[n]*prod(x-y for i,x in enumerate(b) for y in b[i+1:])//prod(fac[x] for x in b)

def zeros(s, hi, i, cont, p):
    if not s:
        if cont == 0:
            yield tuple(p)
        return
    for a in range(min(s,hi), 0, -1):
        t = cont+a*(a-1)//2-i*a
        m = s-a
        if t + m*(m-1)//2-(i+1)*m < 0:
            continue
        if t - (i+1)*m-m*(m-1)//2 > 0:
            continue
        p.append(a)
        yield from zeros(m,a,i+1,t,p)
        p.pop()

def dominates(p, q):
    return all(sum(p[:j]) >= sum(q[:j]) for j in range(1,len(q)+1))

records = []
nz = 0
for p in zeros(n,n,0,0,[]):
    nz += 1
    t = transpose(p)
    if p < t:
        continue
    a = sum((j-i)**2 for i,row in enumerate(p) for j in range(row))-d
    records.append((dim(p),p,a))
print("zero shapes, transpose orbits, self-transpose:", nz,len(records),2*len(records)-nz)
print("required mean omega(3):",target)
cap = (6,)*10+(4,)
for name, test in [
    ("unrestricted",lambda p: True),
    ("at least one orientation dominates (6^10,4)",lambda p: dominates(p,cap) or dominates(transpose(p),cap)),
    ("both orientations dominate (6^10,4)",lambda p: dominates(p,cap) and dominates(transpose(p),cap))
]:
    r = [x for x in records if test(x[1])]
    lo = max((x for x in r if x[2] <= target),default=None)
    up = max((x for x in r if x[2] >= target),default=None)
    print(name,len(r),"below:",lo,"above:",up)
    if lo and up:
        w = (1-F(1,d))*(up[2]-target)/(up[2]-lo[2])
        print("orbit weights:", w,1-F(1,d)-w)

# Only nonintegral-mean subgroups need extra rows: otherwise Fourier
# nonnegativity already implies the second-moment inequality.
stats = Counter()
for h in partitions(n,7):
    b = prod(fac[x] for x in h)
    if b % 4032 and b > 4032:
        stats[h[0]] += 1
print("nonautomatic Young rows of order >4032 by largest block:",sorted(stats.items()))
```
