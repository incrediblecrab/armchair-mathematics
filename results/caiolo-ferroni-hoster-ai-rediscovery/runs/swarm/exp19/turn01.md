```python
from functools import cache
from itertools import product
from math import comb
from fractions import Fraction
from sympy import ZZ, factor
from sympy.polys.rings import ring

R, q, s = ring("q,s", ZZ)
states = [u for u in product(range(3), range(2), range(3), range(3)) if u[0]+u[2] != 3]
rank = {u: sum(u)-int(u[0]+u[2] == 4) for u in states}
levels = [[u for u in states if rank[u] == k] for k in range(7)]

@cache
def gaussian(n, k, block):
    if k < 0 or k > n:
        return R.zero
    if k == 0 or k == n:
        return R.one
    v = (q,s)[block]
    return gaussian(n-1,k-1,block) + v**k * gaussian(n-1,k,block)

def weight(u,v):
    w = R.one
    for b in (0,1):
        i,j = u[2*b:2*b+2]
        I,J = v[2*b:2*b+2]
        if I < i or J < j:
            return R.zero
        w *= gaussian(2-i,I-i,b)*gaussian(1+b-j,J-j,b)*(q,s)[b]**((2-I)*(J-j))
    return w

edges = {(u,v): weight(u,v) for u in states for v in states if rank[u] < rank[v]}
dp = {0: {levels[0][0]: R.one}}
flags = [R.one]
for mask in range(1,32):
    k = mask.bit_length()
    prev = dp[mask ^ (1 << (k-1))]
    dp[mask] = {v: sum((n*edges[u,v] for u,n in prev.items()), R.zero) for v in levels[k]}
    flags.append(sum(dp[mask].values(), R.zero))
beta = flags[:]
for bit in (1,2,4,8,16):
    for mask in range(32):
        if mask & bit:
            beta[mask] -= beta[mask ^ bit]
g = [sum((beta[31 ^ m] for m in range(16) if not (m & (m<<1)) and m.bit_count()==k), R.zero) for k in range(3)]
D = g[1]**2 - 4*g[0]*g[2]

def shift(p,a,b):
    return sum((c * (q+a)**i * (s+b)**j for (i,j),c in p.items()), R.zero)

def val(p,a,b):
    return sum(int(c)*a**i*b**j for (i,j),c in p.items())

print("orbit counts by rank:", list(map(len,levels)))
for k,p in enumerate(g):
    print("gamma", k, "factored:", factor(p.as_expr()))
for a,b in [(2,2),(2,31),(31,2),(31,31)]:
    A,B,C = (val(p,a,b) for p in g)
    print((a,b), "gamma",(A,B,C),"H coeffs through x^2",(A,5*A+B,10*A+3*B+C),"D",B*B-4*A*C)
for offset in (0,1,2):
    d = shift(D,offset,offset)
    print("D shift",offset,"degrees",d.degrees(),"nonzero",len(d),"min",min(d.values()),"corner",d.get((6,12),0),"negative count",sum(c<0 for c in d.values()))
    gs = [shift(p,offset,offset) for p in g]
    found = False
    for b in range(1,61):
        for a in range(1,10*b+1):
            if Fraction(a,b).denominator != b:
                continue
            h = b*b*gs[0] - a*b*gs[1] + a*a*gs[2]
            if h and max(h.values()) < 0:
                print("separator at",Fraction(-a,b), "scaled negative polynomial factored:",factor((b*b*g[0]-a*b*g[1]+a*a*g[2]).as_expr()))
                found = True
                break
        if found:
            break
    if not found:
        print("no coefficientwise separator in rational search")
```
