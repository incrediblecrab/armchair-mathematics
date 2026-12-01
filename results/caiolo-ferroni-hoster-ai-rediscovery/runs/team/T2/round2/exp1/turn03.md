```python
from itertools import combinations, product
from functools import cache
from math import comb, prod

def expand(g):
    return tuple(sum(g[j]*comb(6-2*j,i-j) for j in range(4) if j<=i<=6-j)
                 for i in range(7))

@cache
def grouped(n,c,h=None):
    sizes = (c,0,n-c) if h is None else (c,h-c,n-h)
    def rank(v):
        a,b,e = v
        return min(sum(v),c-1+b+e,7,7 if h is None else 6+e)
    flats = {}
    for v in product(*(range(k+1) for k in sizes)):
        r = rank(v)
        if all(rank(v[:i]+(v[i]+1,)+v[i+1:])>r
               for i in range(3) if v[i]<sizes[i]):
            flats[v] = r
    aug = {}
    H = [0]*8
    for v,r in sorted(flats.items(),key=lambda item:item[1]):
        p = [int(r==0)]+[0]*r
        for u in product(*(range(k+1) for k in v)):
            if u not in aug:
                continue
            d = r-flats[u]
            assert d>0
            k = -(-1)**d * prod(comb(a,b) for a,b in zip(v,u))
            for i,a in enumerate(aug[u]):
                for j in range(d+1):
                    p[i+j] += k*a
        aug[v] = p
        d = 7-r
        k = (-1)**d * prod(comb(a,b) for a,b in zip(sizes,v))
        for i,a in enumerate(p):
            H[d+i] += k*a
    g = []
    for i in range(4):
        g.append(H[i]-sum(a*comb(6-2*j,i-j) for j,a in enumerate(g)))
    assert tuple(H)==expand(g)+(0,)
    return tuple(g)

checks = 0
for n in range(12,19):
    for c in range(3,7):
        for h in range(8,n):
            assert grouped(n,c,h)==tuple(x-y for x,y in zip(grouped(n,c),grouped(h,c)))
            checks += 1
print("independent one-block loss identities:",checks)

def forms(g):
    a,b,c,d = g
    return (d, a-b+c-d, -512*a+64*b-8*c+d, a)

for c in range(3,7):
    Q = {n:forms(grouped(n,c)) for n in range(8,17)}
    minima = []
    for j in range(4):
        d = [(n-6)*Q[n+1][j]-(n+1-c)*Q[n][j] for n in range(8,16)]
        coefs = []
        while d:
            coefs.append(d[0])
            d = [v-u for u,v in zip(d,d[1:])]
        assert coefs[-1]==0
        minima.append(min(coefs[:7]))
    print("c, Q(8), minimum Newton coefficients of D at 8:",c,Q[8],tuple(minima))

# Rebuild a mixed example from the original rank-8 bases, without
# using the nested rank formula, block losses or augmented recursion.
n = 12
E = (1<<n)-1
def mask(labels):
    return sum(1<<(i-1) for i in labels)

F = mask((1,2,3))
blocks = (mask(range(1,9)),mask((1,2,3,7,8,9,10,11,12)))
bases = [b for B in combinations(range(1,n+1),8) if
         all((b:=mask(B)) & ~h for h in blocks)]
rK = [max((s&b).bit_count() for b in bases) for s in range(E+1)]
r = [v-int(v==rK[s|F]) for s,v in enumerate(rK)]
flats = [s for s in range(E+1)
         if all(r[s|(1<<i)]>r[s] for i in range(n) if not s&(1<<i))]
flags = {}
for s in sorted(flats,key=r.__getitem__):
    f = {0:1}
    t = (s-1)&s
    while t:
        if t in flags:
            bit = 1<<(r[t]-1)
            for u,ct in flags[t].items():
                f[u|bit] = f.get(u|bit,0)+ct
        t = (t-1)&s
    flags[s] = f
beta = [flags[E].get(i,0) for i in range(64)]
for j in range(6):
    for i in range(64):
        if i & (1<<j):
            beta[i] -= beta[i^(1<<j)]
g = tuple(sum(beta[63^s] for s in range(32) if not (s&(s<<1)) and s.bit_count()==i)
          for i in range(4))
assert g==tuple(x-y-z for x,y,z in zip(*(grouped(n,3) for n in (12,8,9))))
print("mixed example: K bases, M flat counts, gamma, H*:",
      len(bases),tuple(sum(r[s]==j for s in flats) for j in range(8)),g,expand(g))
```
