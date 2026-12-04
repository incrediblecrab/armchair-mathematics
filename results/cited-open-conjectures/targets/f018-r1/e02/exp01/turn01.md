```python
from collections import defaultdict
from fractions import Fraction
from math import comb

# Signed base-128 digits in order (c,a,b,d,e); all exponents here have
# absolute value < 64, including after a two-unit step in c=p14.
C, A, B, D, E = (128**j for j in range(5))

def unpack(u):
    v = []
    for _ in range(5):
        digit = (u + 64) % 128 - 64
        v.append(digit)
        u = (u - digit) // 128
    assert u == 0
    c, a, b, d, e = v
    return (a, b, c, d, e)

def shift(p, u):
    return {x + u: v for x, v in p.items()}

def add(*ps):
    out = defaultdict(int)
    for p in ps:
        for x, v in p.items():
            out[x] += v
    return out

def mul(p, q):
    out = defaultdict(int)
    for x, v in p.items():
        for y, w in q.items():
            out[x + y] += v*w
    return out

def powers(p, n):
    out = [{0: 1}]
    for _ in range(n):
        out.append(mul(out[-1], p))
    return out

# Ptolemy: b*p24=1+c, c*s=p24+a, a*t=d*s+e*p24.
p24 = {-B: 1, C-B: 1}
s = add(shift(p24, -C), {A-C: 1})
t = add(shift(s, D-A), shift(p24, E-A))
sp, tp = powers(s, 5), powers(t, 5)

def power35(m):
    out = defaultdict(int)
    for u in range(m+1):
        for v in range(m-u+1):
            for w in range(m-u-v+1):
                r = m-u-v-w
                x = -u*D - v*(A+C) + w*(B-C) + r*(E-A-D)
                out[x] += comb(m,u)*comb(m-u,v)*comb(m-u-v,w)
    assert sum(out.values()) == 4**m
    return out

big = {m: power35(m) for m in (16,24,32)}
control = mul(shift(add(s,t), -E), big[24])
wanted = (85189605930, 26293088250, 8413788240)
hits = []
for x, mid in control.items():
    if mid == wanted[1]:
        triple = (control.get(x-C,0), mid, control.get(x+C,0))
        if triple in (wanted, wanted[::-1]):
            hits.append((unpack(x), triple, mid**2-triple[0]*triple[2]))
assert hits, "A5 control did not reproduce"
print("A5 f=1 control (center,triple,minor):", hits, flush=True)

def slice_factor(k, i):
    # Both terms of 1+z, including the unmixed boundary slices.
    W = defaultdict(int)
    for h in (0,1):
        j = i-h
        if 0 <= j <= k:
            for r in range(k-j+1):
                W[(r-k-1)*E] += comb(k,j)*comb(k-j,r)
    return mul(mul(sp[k+1-i], tp[i]), W)

def scan(p, fexp):
    count = neg = eq = holes = 0
    best = None
    for x, L in p.items():
        R = p.get(x+2*C, 0)
        if not R:
            continue
        M = p.get(x+C, 0)
        num, den = M*M, L*R
        count += 1
        neg += num < den
        eq += num == den
        holes += M == 0
        if best is None or num*best[1] < den*best[0]:
            best = (num, den, unpack(x+C)+(fexp,), (L,M,R))
    return (count,neg,eq,holes), best

def minimum(results):
    bs = [b for b in results if b is not None]
    if not bs:
        return None
    n,d,center,triple = min(bs, key=lambda b: Fraction(b[0], b[1]))
    return (str(Fraction(n,d)), center, triple, n-d)

for k in (1,2,4):
    factors = [slice_factor(k,i) for i in range(k+2)]
    for m in (16,24,32):
        stats, bests = [], []
        for i, factor in enumerate(factors):
            p = mul(factor, big[m])
            assert sum(p.values()) == sum(factor.values())*4**m
            counts, best = scan(p, i-k)
            stats.append(counts)
            bests.append(best)
            del p
        print("k,m", (k,m), "pairs,negative,equal,zero-mid", tuple(map(sum,zip(*stats))),
              "pairs by increasing f exponent", [v[0] for v in stats],
              "min (ratio,center in seed order,L/M/R,minor)", minimum(bests),
              "min on mixed slices", minimum(bests[1:-1]), flush=True)
```
