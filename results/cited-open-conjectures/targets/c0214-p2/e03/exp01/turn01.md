```python
from fractions import Fraction as F
from functools import cache
from itertools import combinations
from math import comb, factorial

def choose(n, k):
    return comb(n, k) if 0 <= k <= n else 0

def det(a):
    a = [row[:] for row in a]
    n, sign, prev = len(a), 1, 1
    if not n:
        return 1
    for i in range(n - 1):
        if not a[i][i]:
            h = next((h for h in range(i + 1, n) if a[h][i]), None)
            if h is None:
                return 0
            a[i], a[h] = a[h], a[i]
            sign = -sign
        pivot = a[i][i]
        for h in range(i + 1, n):
            for k in range(i + 1, n):
                a[h][k] = (pivot*a[h][k] - a[h][i]*a[i][k]) // prev
        prev = pivot
    return sign*a[-1][-1]

def minors(lam, mu):
    y = lam[1:]
    def entry(i, k):
        d = k - i
        if i < len(mu):
            return choose(y[k] - mu[i] + d, d) if y[k] >= mu[i] else 0
        return choose(y[k] - 1 + d, d) + choose(y[k] - 2 + d, d-1)
    a = [[entry(i,k) for k in range(len(y))] for i in range(len(y)-1)]
    return tuple(det([row[:j] + row[j+1:] for row in a]) for j in range(len(y)))

def parts(p):
    for k in range(p+1):
        for x in combinations(range(p,0,-1),k):
            yield x

def inside(a,b):
    return len(a) <= len(b) and all(x <= y for x,y in zip(a,b))

@cache
def direct(hi,lo):
    return sum(inside(lo,x) and inside(x,hi) for x in parts(hi[0] if hi else 0))

pairs = determinants = inaccessible = steps = 0
for lam in parts(8):
    r = len(lam)
    if r < 2:
        continue
    E = minors(lam,())
    for mu in parts(lam[0]):
        if len(mu) > r-2 or not inside(mu,lam):
            continue
        C = minors(lam,mu)
        prefix_ok = True
        for j in range(1,r):
            expected = direct(lam[j+1:],mu[j-1:]) if prefix_ok else 0
            assert C[j-1] == expected, (lam,mu,j,C,expected)
            prefix_ok &= j > len(mu) or mu[j-1] <= lam[j]
        determinants += r-1
        if not prefix_ok:
            inaccessible += 1
            continue
        assert C[-1] == E[-1] == 1
        assert all(x*v <= y*u for x,y,u,v in zip(C,C[1:],E,E[1:])), (lam,mu,C,E)
        pairs += 1
    for q in range(1,r):
        assert minors(lam,lam[1:q]) == (0,)*(q-1) + E[q-1:]
        steps += 1
print("minor checks, admissible ratio vectors, inaccessible prefix cases, attained steps:",
      determinants,pairs,inaccessible,steps,flush=True)

@cache
def free(hi):
    if not hi:
        return (1,)
    tail = free(hi[1:])
    prefix = 0
    out = [1]
    for v in range(1,hi[0]+1):
        if v-1 < len(tail):
            prefix += tail[v-1]
        out.append(prefix)
    return tuple(out)

@cache
def weight(p,j,y):
    return F((p-y-2*j)*factorial(p-j-1)*factorial(y+j-1),factorial(p+y))

def suffixes(lam):
    p,r = lam[0],len(lam)
    s = F(1,r*comb(p,r))
    out = []
    for j in range(r-1,0,-1):
        s += sum(free(lam[j+1:]))*weight(p,j,lam[j])
        out.append(s)
    return out[::-1]

@cache
def straight(lam):
    return suffixes(lam)[0]

total = mixed = lower = 0
minimum = mixed_min = None
negative = None
for lam in parts(15):
    p,r = (lam[0] if lam else 0),len(lam)
    if r < 2:
        continue
    S = suffixes(lam)
    base = F(1,r*comb(p,r))
    signs = [p-lam[j]-2*j for j in range(1,r)]
    for q,s in enumerate(S,1):
        total += 1
        packed = (p,) + tuple(p-j for j in range(1,q)) + lam[q:]
        b = straight(packed)
        assert s >= b and (q == 1 or s > b), (lam,q,s,packed,b)
        record = (s/base,lam,q,s,b)
        if minimum is None or record < minimum:
            minimum = record
        if any(z>0 for z in signs[:q-1]) and any(z<0 for z in signs[q-1:]):
            mixed += 1
            if s < min(S[0],base):
                lower += 1
                if mixed_min is None or record < mixed_min:
                    mixed_min = record
        if s < 0:
            negative = (lam,q,s)
            break
    if negative:
        break
print("suffixes, positive-before-negative cuts, below both endpoints:",total,mixed,lower)
print("minimum (S/base,lambda,q,S,packed straight):",minimum)
print("minimum below both endpoints:",mixed_min)
print("negative:",negative)
```
