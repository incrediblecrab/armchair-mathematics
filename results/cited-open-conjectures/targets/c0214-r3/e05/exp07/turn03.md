```python
from fractions import Fraction as Q
from functools import cache
from math import comb, factorial as fac, lcm

@cache
def beta(i, j):
    return Q(fac(i)*fac(j), fac(i+j+1))  # integral x^i (1-x)^j dx

@cache
def cap_gain(b, a):
    # Predicted increase in G'(0) when a cap grows from a to a+1.
    D = b-1
    j = D-a-1
    return Q(fac(j)*fac(a), fac(D)) * sum(
        comb(k,j)*comb(l,j)*beta(k+1,l+1)
        for k in range(j,D) for l in range(j,D)
    )

def prediction(b,h,p):
    unit = beta(b-1,b-1)
    parent = 2**(b-1)*unit + sum(cap_gain(b,a) for a in range(h)) + sum(
        cap_gain(b,a) for a in range(p))
    return parent, -unit/(b-1), Q(0)  # G'(0), G'(-1), G'(-2)

def direct(b,h,ps):
    size = 1 << b
    rows = b-min(ps)
    edges = [[] for _ in range(rows)]
    for v in range(size):
        if not h <= v.bit_count() <= rows:
            continue
        bits = v
        while bits:
            bit = bits & -bits
            bits -= bit
            prev = bit >> 1
            if prev & v:
                continue
            u = v-bit+prev
            if u.bit_count() >= h:
                edges[bits.bit_count()].append((u,v))
    tops = [size-(1<<p) for p in ps]
    d = (b*(b+1)-h*(h+1)-min(ps)*(min(ps)+1))//2
    den = lcm(*range(1,d+2))
    ans = [[0,0,0] for p in ps]
    f = [0]*size
    f[(1<<h)-1] = 1
    H = 0
    for k in range(1,d+1):
        H += den//k
        g = f.copy()
        for row in edges:
            for u,v in row:
                g[v] += g[u]
        f = [x-y for x,y in zip(g,f)]
        sign = (-1)**(k-1)
        for top, row in zip(tops,ans):
            c = sign*f[top]
            row[0] += c*(den//k)
            row[1] += c*H
            row[2] += c*(k+1)*(H+den//(k+1)-den)
    return [tuple(Q(v,den) for v in row) for row in ans]

n = 0
for b in range(5,14):
    nb = 0
    for h in range((b-3)//2+1):
        ps = list(range(h,b-h-2))
        for p, actual in zip(ps,direct(b,h,ps)):
            pred = prediction(b,h,p)
            assert pred == actual, ((b,h,p),pred,actual)
            nb += 1
            if (b,h,p)==(13,3,5):
                print("seed derivatives at 0,-1,-2:", *actual)
                print("seed staircase baseline and individual cap increments:",
                      2**12*beta(12,12), [str(cap_gain(b,a)) for a in range(5)])
    n += nb
    print("b, exact strict-chain derivative triples matched:", b, nb, flush=True)
print("matched",n,"triples including straight and symmetric controls")
assert prediction(36,2,3)[0]-2*prediction(36,2,3)[1] == Q(
    224884487766751,52132402370014140958023240)
print("independent width-36 two-end coefficient matched")
```
