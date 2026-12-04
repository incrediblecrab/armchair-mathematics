```python
from math import factorial, prod, isqrt
from fractions import Fraction as F
from collections import Counter
from functools import cache

q = 4032
limit = 24883200
fac = [factorial(i) for i in range(65)]
P = (13,11,8,6,6,5,4,3,3,2,1,1,1)
w = F(1514831,1605632)
B = sum(1 << (x+len(P)-1-i) for i,x in enumerate(P))

@cache
def degree(b):
    pos = tuple(i for i in range(b.bit_length()) if b & (1 << i))
    n = sum(pos)-len(pos)*(len(pos)-1)//2
    return fac[n]*prod(x-y for i,x in enumerate(pos) for y in pos[:i])//prod(fac[x] for x in pos)

@cache
def char(b,t):
    if not t:
        return degree(b)
    k = t[0]
    moves = b & ~(b << k) & ~((1 << k)-1)
    v = 0
    while moves:
        x = moves & -moves
        moves -= x
        y = x >> k
        sign = -1 if (b & (x-2*y)).bit_count()%2 else 1
        v += sign*char(b^x^y,t[1:])
    return v

D = degree(B)

def parts(s,hi):
    if not s:
        yield ()
    for k in range(min(s,hi),0,-1):
        for t in parts(s-k,k):
            yield (k,)+t

def central(t):
    return prod(k**m*fac[m] for k,m in Counter(t).items())

local = {k:[(tuple(x for x in p if x>1),fac[k]//central(p)) for p in parts(k,k)] for k in range(2,8)}

@cache
def lower(t):
    s = sum(t)
    if (s-len(t))%2:
        return 0
    if s <= 12:
        return char(B,t)
    return -min(D,isqrt(fac[64-s]*central(t)))

# For a transpose pair the sum of the two invariant dimensions,
# divided by 2, is (1/|H|) sum_{even h in H} chi_P(h).
# The other orbits' invariant dimensions are all nonnegative.
counts = Counter()
failed = []
minimum = None

def visit(rem,hi,b,h,index):
    global minimum
    if b>q:
        u = b%q
        assert sum(index.values()) == b and u
        s = sum(v*lower(t) for t,v in index.items())
        lhs = q*b*w.numerator*s
        rhs = w.denominator*D*u*(q-u)
        if lhs >= rhs:
            counts["certified"] += 1
            ratio = F(lhs,rhs)
            if minimum is None or ratio<minimum[0]:
                minimum = (ratio,h,b,s)
        else:
            counts["not certified"] += 1
            failed.append((b,h,F(lhs,rhs)))
    for k in range(min(hi,rem),1,-1):
        nb = b*fac[k]
        if nb>limit or nb%q==0:
            continue
        ni = Counter()
        for a,v in index.items():
            for e,m in local[k]:
                ni[tuple(sorted(a+e,reverse=True))] += v*m
        visit(rem-k,k,nb,h+(k,),ni)

visit(64,7,1,(),{():1})
print("all deficient orders in (4032,24883200]:",dict(counts))
print("least certified lower-bound ratio; blocks, order, lower character sum:",minimum)
print("uncertified:",sorted(failed)[:15])
print("character and centralizer bound cache:",lower.cache_info(),char.cache_info())
```
