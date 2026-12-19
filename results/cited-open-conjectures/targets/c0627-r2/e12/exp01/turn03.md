```python
from collections import Counter
from functools import lru_cache
from math import comb, prod

# One projected support for testing sharpness against ALL flats, not just
# the heavy span. Its fixed lifts are 0, e1,...,e5, -e1,...,-e5, s, -s.
E = [tuple(int(i == j) for j in range(5)) for i in range(5)]
X = [(0,)*5] + E + [tuple(-z for z in e) for e in E] + [(1,)*5, (-1,)*5]

def affdim(indices):
    origin = X[indices[0]]
    pivots = {}
    for i in indices[1:]:
        v = [(x-y) % 3 for x, y in zip(X[i], origin)]
        for j in range(5):
            if v[j] == 0:
                continue
            if j not in pivots:
                pivots[j] = [(v[j]*x) % 3 for x in v]
                break
            c = v[j]
            v = [(x-c*y) % 3 for x,y in zip(v,pivots[j])]
    return len(pivots)

maxpop = [0]*6
for mask in range(1,1<<13):
    I = [i for i in range(13) if mask >> i & 1]
    h = affdim(I)
    for j in range(h,6):
        maxpop[j] = max(maxpop[j],len(I))
print("maximum support intersection by affine dimension:",maxpop)
assert all(2*maxpop[h] < 14+2*h for h in range(5))

def caps(n,total,top):
    if n == 0:
        if total == 0:
            yield ()
        return
    for m in range((total+n-1)//n,min(top,total-n+1)+1):
        for rest in caps(n-1,total-m,m):
            yield (m,)+rest

# Exact indexed N45 for this single fixed lift. Given the difference at
# (+s,-s), the five axis differences are independently forced modulo nine.
@lru_cache(None)
def pairpoly(a,b,d):
    f = Counter()
    for i in range(a+1):
        for j in range(b+1):
            if (i-j)%9 == d:
                f[i+j] += comb(a,i)*comb(b,j)
    return tuple(sorted(f.items()))

def n45(m):
    total = 0
    for d in range(9):
        dp = [comb(m[0],j) for j in range(m[0]+1)] + [0]*(45-m[0])
        factors = [(m[11],m[12],d)] + [(m[i],m[i+5],(-d)%9) for i in range(1,6)]
        for a,b,r in factors:
            e = [0]*46
            for shift,w in pairpoly(a,b,r):
                for j in range(46-shift):
                    e[j+shift] += dp[j]*w
            dp = e
        total += dp[45]
    return total

def simple_witness(m):
    x = [0]*13
    x[0] = 5
    pairs_left = 20
    for i,j in [(i,i+5) for i in range(1,6)]+[(11,12)]:
        x[i] = x[j] = min(m[i],m[j],pairs_left)
        pairs_left -= x[i]
    assert pairs_left == 0 and sum(x)==45 and all(i<=j for i,j in zip(x,m))
    assert all(sum(x[i]*X[i][j] for i in range(13))==0 for j in range(5))
    return tuple(x),prod(comb(a,b) for a,b in zip(m,x))

hist = Counter()
low = []
for m in caps(13,85,8):
    A = sum(v>=6 for v in m)
    p = sum(v//3 for v in m)
    assert affdim(list(range(A)))==5  # first six labels form an affine basis
    hist[m[0],p] += 1
    if m[0]==8 and p<=22:
        x,weight = simple_witness(m)
        N = n45(m)
        assert N>=weight>0
        low.append((N,m,x,weight,p))

for M in (7,8):
    print("maximum",M,"packet total -> sorted patterns:",
          {p:hist[M,p] for p in range(20,27) if hist[M,p]})
print("max-eight patterns with a simultaneous miss of every flat and the old sufficient screen:",len(low))
print("fixed-lift minimum (N45, multiplicities, witness, witness weight, packets):",min(low))
print("fixed-lift maximum N45 on those misses:",max(low)[0])
```
