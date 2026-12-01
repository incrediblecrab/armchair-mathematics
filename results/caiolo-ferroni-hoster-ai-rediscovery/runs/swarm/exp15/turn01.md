```python
from itertools import product
from math import comb, prod
from fractions import Fraction

def gamma(lengths, caps, R):
    def rank(u):
        return min(R, sum(u), 1 + sum(min(a, k) for a, k in zip(u, caps)))
    assert rank(lengths) == R
    types = []
    for u in product(*(sorted(set(range(min(n, k) + 1)) | {n})
                       for n, k in zip(lengths, caps))):
        r = rank(u)
        if r < R and all(rank(u[:i] + (a+1,) + u[i+1:]) > r
                         for i, a in enumerate(u) if a < lengths[i]):
            types.append((r, u))
    types.sort()
    size = 1 << (R-1)
    f = [0]*size
    f[0] = 1
    dp = [{0: 1}]
    for j, (r, v) in enumerate(types[1:], 1):
        bit = 1 << (r-1)
        counts = {}
        for i in range(j):
            q, u = types[i]
            if q >= r or any(a > b for a, b in zip(u, v)):
                continue
            w = prod(comb(n-a, b-a) for n, a, b in zip(lengths, u, v))
            for mask, h in dp[i].items():
                m = mask | bit
                counts[m] = counts.get(m, 0) + w*h
        dp.append(counts)
        for mask, h in counts.items():
            f[mask] += h
    for i in range(R-1):
        bit = 1 << i
        for m in range(size):
            if m & bit:
                f[m] -= f[m ^ bit]
    return tuple(sum(f[size-1 ^ m] for m in range(size//2)
                     if not (m & (m << 1)) and m.bit_count() == j)
                 for j in range((R-1)//2+1))

assert gamma((4,), (2,), 3) == (3, 5)
assert gamma((2,1,3), (1,1,3), 6) == (1,52,136)

def newton_table(caps, active):
    R = sum(caps) + 1
    origin = tuple(k+a for k, a in zip(caps, active))
    degrees = tuple(k*a for k, a in zip(caps, active))
    indices = list(product(*(range(d+1) for d in degrees)))
    vals = {i: gamma(tuple(o+j for o,j in zip(origin,i)), caps, R) for i in indices}
    table = {}
    for i in indices:
        vec = [0]*len(vals[i])
        for h in product(*(range(j+1) for j in i)):
            w = (-1)**(sum(i)-sum(h))*prod(comb(j,t) for j,t in zip(i,h))
            for l, v in enumerate(vals[h]):
                vec[l] += w*v
        table[i] = tuple(vec)
    for off in [tuple((3*k+4)*a for k,a in zip(caps,active))]:
        predicted = tuple(sum(v[l]*prod(comb(z,j) for z,j in zip(off,i))
                              for i,v in table.items()) for l in range(len(vec)))
        assert predicted == gamma(tuple(o+j for o,j in zip(origin,off)), caps, R)
    return table

def ev(g,t):
    p,q = t.numerator,t.denominator
    return sum(c*p**j*q**(len(g)-1-j) for j,c in enumerate(g))

for caps, example in [((1,1,3),(37,4,8)), ((1,2,3),(37,7,4))]:
    base, diff = [], []
    for a in product(range(2),repeat=3):
        if not any(a):
            continue
        tab = newton_table(caps,a)
        base.append(tab[(0,0,0)])
        diff.extend(v for i,v in tab.items() if any(i) and any(v))
    vectors = base+diff
    print("caps",caps,"base/nonzero differences",len(base),len(diff),
          "coordinate minima",tuple(map(min,zip(*vectors))))
    ts = sorted({Fraction(-p,q) for p in range(1,41) for q in range(1,81)})
    signs = {t: (1 if all(ev(g,t)>0 for g in base) and all(ev(g,t)>=0 for g in diff)
                 else -1 if all(ev(g,t)<0 for g in base) and all(ev(g,t)<=0 for g in diff)
                 else 0) for t in ts}
    runs = []
    for t in ts:
        s = signs[t]
        if not runs or runs[-1][0] != s:
            runs.append((s,[]))
        runs[-1][1].append(t)
    for s, band in runs:
        if s:
            t = min(band,key=lambda t:(abs(t.numerator)+t.denominator,abs(t)))
            print("  common sign",s,"from",band[0],"to",band[-1],
                  "simple test",t,"min signed numerator (base/all)",
                  min(s*ev(g,t) for g in base),min(s*ev(g,t) for g in vectors))
    g = gamma(example,caps,sum(caps)+1)
    print("example lengths",example,"gamma",g)
```

