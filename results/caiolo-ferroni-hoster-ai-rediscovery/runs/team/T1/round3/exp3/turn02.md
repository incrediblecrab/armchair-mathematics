```python
from math import comb, prod
from fractions import Fraction as F
from functools import cache

@cache
def S(n,b):
    if b == 0:
        return int(n == 0)
    if b > n:
        return 0
    return S(n-1,b-1) + b*S(n-1,b)

# Recompute symbolically in m, without interpolation or singleton inclusion-exclusion.
# P_n = H_{n,n}, D_n = H_{n,k+1}-H_{n,k}; each row is [m^e] in ascending x.
P, D = {1:[[1]]}, {1:[]}

def box(rows, gap):
    return [[sum(r[max(0,i-gap):i+1]) for i in range(len(r)+gap)] for r in rows]

def add_shift(out, rows, shift, weight):
    if weight:
        for e,r in enumerate(rows):
            dest = out[e+shift]
            for i,a in enumerate(r):
                dest[i] += weight*a

def gamma(row):
    r = list(row)
    g = []
    for i in range((len(r)+1)//2):
        a = r[i]
        g.append(a)
        for j in range(len(r)-2*i):
            r[i+j] -= a*comb(len(r)-1-2*i,j)
    assert not any(r)
    return g

cuts = {
    7:[-2,1], 8:[-3,0], 9:[-4,-1,1], 10:[-5,-2,0],
    11:[-5,-3,-1,2], 12:[-6,-3,-1,1], 13:[-7,-4,-2,0,2],
    14:[-7,-4,-2,-1,1], 15:[-8,-4,-3,-1,0,3],
    16:[-8,-5,-3,-2,0,2], 17:[-9,-5,-4,-2,-1,1,3],
    18:[-9,-6,-4,-3,-2,0,2]
}

def sign_tests(g,n):
    d = len(g)-1
    v = [g[0]]
    for i, exponent in enumerate(cuts[n],1):
        c = F(2)**exponent
        v.append((-1)**i * sum(a*(-c.numerator)**j*c.denominator**(d-j)
                                 for j,a in enumerate(g)))
    return v + [g[-1]]

def shifted_min(rows, center, n):
    vals = list(map(lambda r: sign_tests(r,n),rows))
    return min(sum(comb(e,h)*center**(e-h)*vals[e][i] for e in range(h,len(vals)))
               for h in range(len(vals)) for i in range(len(vals[0])))

for n in range(2,19):
    p = [[0]*n for _ in range(n)]
    p[0] = [(-1)**(n+1)]*n
    delta = [[0]*n for _ in range(n-1)]
    for b in range(1,n):
        gap = n-b
        w = (-1)**(gap+1)
        pb = box(P[b],gap)
        for z in range(gap+1):
            add_shift(p,pb,gap-z,w*comb(n,z)*S(n-z,b))
        # One newly admissible singleton zero block; or one newly marked singleton
        # among the b ordinary blocks, with S(n-1,b-1) remaining partitions.
        add_shift(delta,pb,gap-1,w*S(n-1,b))
        add_shift(delta,box(D[b],gap),gap,w*S(n-1,b-1))
    P[n],D[n] = p,delta
    for m in (2,3,4,8,32):
        assert sum(r[0]*m**e for e,r in enumerate(p)) == prod(1+i*m for i in range(n))
        assert sum(r[0]*m**e for e,r in enumerate(delta)) == prod(1+i*m for i in range(n-1))
    if n < 7:
        continue
    base = [r[:] for r in p]
    add_shift(base,delta,0,-n)
    if n == 7:
        h = tuple(sum(r[i]*4**e for e,r in enumerate(base)) +
                  3*sum(r[i]*4**e for e,r in enumerate(delta)) for i in range(n))
        assert h == (4385745,114700900,605015415,1018749880,605015415,114700900,4385745)
    generators = [list(map(gamma,q)) for q in (base,delta,p)]
    print("rank",n,"min signed coefficients in powers of m-2 (k=0, one-mark increment, k=n):",
          tuple(shifted_min(q,2,n) for q in generators),
          "in powers of m-1:",tuple(shifted_min(q,1,n) for q in generators),
          flush=True)
```
