```python
from fractions import Fraction
from math import comb, factorial
from time import monotonic

def ideal_data(rows):
    states = [()]
    for i, (left, right) in enumerate(rows):
        width = right - left + 1
        states = [s + (v,) for s in states for v in range(1 + (
            width if i == 0 else min(width, max(0, rows[i-1][0] + s[-1] - left))
        ))]
    index = {s: j for j, s in enumerate(states)}
    sweeps = []
    for i in range(len(rows)):
        edges = []
        for j, s in enumerate(states):
            if s[i]:
                k = index.get(s[:i] + (s[i]-1,) + s[i+1:])
                if k is not None:
                    edges.append((j, k))
        sweeps.append(edges)
    return states, sweeps

def strict_step(f, sweeps):
    g = f.copy()
    # Increasing top rows first keeps intermediate prefixes order ideals.
    for edges in sweeps:
        for j, k in edges:
            g[j] += g[k]
    return [b-a for a, b in zip(f, g)]

def nested_counts(band, r):
    states, sweeps = ideal_data(band)
    n = len(states)
    a = sum(v-u+1 for u, v in band)
    bottom_left = len(band) + 1
    gates = [[i for i, s in enumerate(states)
              if s[-1] >= bottom_left+j-band[-1][0]+1] for j in range(r)]
    layers = [[0]*n for _ in range(r+1)]
    layers[0][0] = 1
    D = []
    for K in range(a+1):
        if K:
            layers = [strict_step(f, sweeps) for f in layers]
        for j, gate in enumerate(gates):
            src, dst = layers[j:j+2]
            for i in gate:
                dst[i] += src[i]
        D.append(layers[-1][-1])
    return D

def full_counts(rows):
    states, sweeps = ideal_data(rows)
    f = [1] + [0]*(len(states)-1)
    C = [f[-1]]
    for _ in range(sum(v-u+1 for u, v in rows)):
        f = strict_step(f, sweeps)
        C.append(f[-1])
    return C

def monomial_numerators(C):
    d = len(C)-1
    scale = factorial(d)
    out = [0]*(d+1)
    falling = [1]
    for k, count in enumerate(C):
        weight = count*(scale//factorial(k))
        for j, v in enumerate(falling):
            out[j] += weight*v
        falling = [b-k*a for a, b in zip(falling+[0], [0]+falling)]
    assert sum(out) == scale and out[0] == 0
    return out, scale

def check(band, r, show=False):
    h = len(band)
    rows = band + [(h+1,h+r)]
    lam = tuple(v-i+1 for i, (_,v) in enumerate(rows,1))
    mu = tuple(u-i for i,(u,_) in enumerate(rows,1) if u>i)
    D = nested_counts(band,r)
    C = full_counts(rows)
    assert C == [sum(comb(r,j)*D[i-j] for j in range(r+1)
                     if 0 <= i-j < len(D)) for i in range(len(C))]
    linear = sum(Fraction((-1)**(K-1)*v, K*comb(K+r,r))
                 for K,v in enumerate(D) if K)
    nums, den = monomial_numerators(C)
    assert linear == Fraction(nums[1],den)
    print("r",r,"lambda",lam,"mu",mu,"degree",len(C)-1,
          "linear",linear,"positive degrees",sum(v>0 for v in nums),
          "F(2)",2*C[1]+C[2], flush=True)
    if show:
        print("D by K:", D, flush=True)
    for j,v in enumerate(nums):
        if v < 0:
            print("COUNTEREXAMPLE",lam,mu,j,Fraction(v,den),"C",C,flush=True)
            raise SystemExit

start = monotonic()
for w in (5,3,4,6,7,8):
    lam = (w+8,w+6,w+4,w+2,w)
    mu = (8,5,2,1,0)
    band = [(i+m,i+l-1) for i,(m,l) in enumerate(zip(mu,lam),1)]
    check(band,2,show=(w==5))
for h,w in ((5,4),(5,5),(6,4),(7,5)):
    c = [h]
    for j in range(h-1):
        c.append(c[-1]+(1 if j%2==0 else w-2))
    check([(u,u+w-1) for u in reversed(c)],1)
print("elapsed",round(monotonic()-start,2),flush=True)
```
