```python
from functools import cache
from math import comb

@cache
def gaussian(n, k, q):
    if not 0 <= k <= n:
        return 0
    if k == 0:
        return 1
    return gaussian(n-1,k-1,q) + q**k * gaussian(n-1,k,q)

# Independent flag count: descend inside a fixed projective-flat x subset.
@cache
def below(a, j, ranks, q):
    if not ranks:
        return 1
    r = ranks[-1]
    return sum(gaussian(a,i,q)*comb(j,r-i)*below(i,r-i,ranks[:-1],q)
               for i in range(max(0,r-j), min(a,r)+1))

def gamma_flags(q, p, s, b):
    n = p*s
    alpha = [1]
    for mask in range(1,32):
        ranks = tuple(i+1 for i in range(5) if mask >> i & 1)
        r, rest = ranks[-1], ranks[:-1]
        f = sum(gaussian(6,a,q)*comb(n,r-a)*below(a,r-a,rest,q)
                for a in range(r+1))
        if r == 5:
            block = 1 if not rest else comb(s,rest[-1])*below(0,rest[-1],rest[:-1],q)
            f += b*(block - comb(s,5)*below(0,5,rest,q))
        alpha.append(f)
    beta = alpha.copy()
    for i in range(5):
        for m in range(32):
            if m >> i & 1:
                beta[m] -= beta[m^(1<<i)]
    g = [0,0,0]
    for m in range(16):
        if not (m & (m<<1)):
            g[m.bit_count()] += beta[31^m]
    return tuple(g)

def polar(g,h):
    a,b,c = g
    u,v,w = h
    return b*v-2*(a*w+c*u)

def full(g):
    return tuple(sum(g[j]*comb(5-2*j,k-j)
                     for j in range(3) if 0<=k-j<=5-2*j)
                 for k in range(6))

# Every admissible (q-2,p-s,s-6) dominates at least one of these
# corners. The previous Newton certificates are coordinatewise monotone.
for s in (6,7):
    L,one,R = (gamma_flags(2,7,s,b) for b in (0,1,7**5))
    delta = tuple(y-x for x,y in zip(L,one))
    assert R == tuple(x+7**5*y for x,y in zip(L,delta))
    print("corner (q,p,s)",(2,7,s),"G0",L,"delta",delta,"Gmax",R)
    print("Bernstein coefficients:",(polar(L,L),polar(L,R),polar(R,R)))
    if s==6:
        print("H* at right endpoint, constant first:",full(R))
```
