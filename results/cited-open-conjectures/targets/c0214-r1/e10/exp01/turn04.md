```python
from functools import lru_cache
from fractions import Fraction
from math import comb, lcm

# Recheck width 12 in a different polynomial representation and compute
# the minimum integral without presuming which shape attains it.
w = 12
n = 1 << (w-1)
stride = w+1
bits = 120
B = 1 << bits
mask = B-1
maxsize = w*(w+1)//2
M = lcm(*range(1, maxsize+1))
weights = [()] + [tuple(M//(m*comb(m-1,j)) for j in range(m))
                  for m in range(1,maxsize+1)]
assert all(weights[m][j]*m*comb(m-1,j) == M
           for m in range(1,maxsize+1) for j in range(m))

def diagram(parts):
    return sum(((1 << a)-1) << (stride*i+i) for i,a in enumerate(parts))

parts = [tuple(j+1 for j in reversed(range(w-1)) if u >> j & 1)
         for u in range(n)]
inner = [diagram(mu) for mu in parts]
guard = sum(1 << (i*stride+w) for i in range(w))
pad = (guard >> w)*((1 << w)-1)

def moves(u, up):
    steps = []
    if up and not (u & 1):
        steps.append(1)
    for j in range(w-1):
        if not (u >> j & 1):
            continue
        if up and j+1 < w-1 and not (u >> (j+1) & 1):
            steps.append(1 << j)
        if not up and (not j or not (u >> (j-1) & 1)):
            steps.append(-(1 << max(j-1,0)))
    subs = [(u,0)]
    for s in steps:
        subs += [(v+s,k+1) for v,k in subs]
    return [(v, (-(1+B))**(k-1)) for v,k in subs[1:]]

up = [moves(u,True) for u in range(n)]

@lru_cache(maxsize=16384)
def integral(h,m):
    # h encodes (1+z)^(m-1) K(z/(1+z)) at z=B.
    # Given the checked bound on child digits, the <2^w terms on
    # either side, each elevated by at most w degrees, cannot carry.
    assert h > 0
    j = total = 0
    ww = weights[m]
    while h:
        a = h & mask
        assert a < B >> (2*w+4) and j < m
        total += a*ww[j]
        h >>= bits
        j += 1
    return total

def actual(h,degree):
    a = []
    while h:
        c = h & mask
        if 2*c >= B:
            c -= B
        a.append(c)
        h = (h-c) >> bits
    if not a:
        return "zero"
    while sum(a[::2]) == sum(a[1::2]):
        for j in range(1,len(a)):
            a[j] -= a[j-1]
        assert a.pop() == 0
        degree -= 1
    return degree, [(j,c) for j,c in enumerate(a) if c]

db = []
least = None
ties = count = 0
for v,tail in enumerate(parts):
    la = (w,)+tail
    lam = diagram(la)
    prev = [(db[z],c) for z,c in moves(v,False)]
    row = [0]*n
    db.append(row)
    for u in range(n-1,-1,-1):
        mu = parts[u]
        if len(la)==len(mu) and tail and la[-1]==mu[-1]:
            row[u] = db[v & (v-1)][u & (u-1)]
            continue
        if inner[u] & ~lam:
            continue
        p = lam ^ inner[u]
        if (((p+pad)&guard) >> stride) != (((p & (p >> stride))+pad)&guard):
            continue
        m = p.bit_count()
        count += 1
        if m == 1:
            h,lo,hi = 1,0,0
        else:
            # Removing k cells leaves a degree-(m-1-k) representation.
            # Elevate by k-1 before adding the signed boundary terms.
            lo = sum(c*row[z] for z,c in up[u])
            hi = sum(c*r[u] for r,c in prev)
            h = (lo << bits)+hi
        row[u] = h
        val = integral(h,m)
        if least is None or val < least:
            least,ties,best = val,1,(la,mu,m,h,lo,hi)
        elif val == least:
            ties += 1
        if v == n-1 and not u:
            print("full staircase:", "integral",Fraction(val,M),
                  "Dmin",actual(lo,m-2),"Dmax",actual(hi,m-2),
                  "K",actual(h,m-1),flush=True)

la,mu,m,h,lo,hi = best
print("width",w,"cores",count,"minimum integral",Fraction(least,M),
      "number attaining minimum",ties,"first minimizer",la,mu,
      "K at actual Bernstein degree",actual(h,m-1),flush=True)
```
