```python
from math import factorial, prod, isqrt
from functools import cache
from collections import Counter

q = 4032
fac = [factorial(i) for i in range(65)]
square = (8,)*8
empty = (0,)*8

@cache
def completions(p):
    # The unfilled part of the square, rotated by 180 degrees, is straight.
    r = tuple(8-x for x in reversed(p))
    b = tuple(x+7-i for i,x in enumerate(r))
    return fac[sum(r)]*prod(x-y for i,x in enumerate(b) for y in b[i+1:])//prod(fac[x] for x in b)

D = completions(empty)
assert D == 22081374992701950398847674830857600
cut = isqrt(1008*8192*D)+1

@cache
def step(p,k):
    lo = p
    hi = (8,)+p[:-1]
    result = []
    a = list(p)
    def rec(i,left):
        if not left:
            result.append(tuple(a))
            return
        if i==8:
            return
        for inc in range(min(left,hi[i]-lo[i])+1):
            a[i] = lo[i]+inc
            rec(i+1,left-inc)
        a[i] = lo[i]
    rec(0,k)
    return tuple(result)

counts = Counter()
resbits = Counter()
worst = []
smallest_pass = None
def visit(rem,hi,b,blocks,vec):
    global smallest_pass
    if b>q:
        u = b%q
        K = sum(x*completions(p) for p,x in vec.items())
        assert K>0
        if q*b*b*K >= u*(q-u)*8192*D:
            counts["square Kostka passes"] += 1
            if smallest_pass is None or b<smallest_pass[0]:
                smallest_pass=(b,blocks,K)
        else:
            counts["residual"] += 1
            resbits[b.bit_length()] += 1
            worst.append((b,blocks,K))
    for k in range(min(hi,rem),1,-1):
        nb = b*fac[k]
        if nb%q==0 or nb>=cut:
            continue
        nv = {}
        for p,x in vec.items():
            for t in step(p,k):
                nv[t] = nv.get(t,0)+x
        visit(rem-k,k,nb,blocks+(k,),nv)
visit(64,7,1,(),{empty:1})
print("square cutoff",cut,"limited DP",dict(counts),"smallest pass",smallest_pass)
print("remaining counts by order bit length",sorted(resbits.items()))
print("largest remaining orders and nontrivial blocks",sorted(worst,reverse=True)[:12])
print("cached transitions",step.cache_info(),"completion degrees",completions.cache_info())
```
