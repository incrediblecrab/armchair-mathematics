```python
from collections import Counter
from fractions import Fraction
from functools import cache
from math import comb, factorial, lcm

lam = (13, 11, 9, 7, 5, 2)
mu = (8, 5, 2, 1, 0, 0)
d = sum(lam) - sum(mu)
D = lcm(*range(1, d+1))

@cache
def beta_scaled(a,b):
    v = Fraction(D*factorial(a-1)*factorial(b-1), factorial(a+b-1))
    assert v.denominator == 1
    return v.numerator

def walk_linear(S,E,r):
    h = len(S)
    x = E[0]-h
    ans = beta_scaled(h+r,x+1)
    cols = Counter()
    for m in range(r):
        if h == 1 or h+m < S[-2]:
            ans += beta_scaled(h+m+1,x+1)
        else:
            cols[h+m] += 1
    for i in range(h,1,-1):
        up = Counter()
        for c in range(h,E[i-1]+1):
            v = cols[c]
            if not v:
                continue
            if c == E[i-1]:
                ans += v*beta_scaled(c,x+h-i+2)
            else:
                cols[c+1] += v
                if i > 2 and c >= S[i-3]:
                    up[c] += v
                else:
                    ans += v*beta_scaled(c+1,x+h-i+2)
        cols = up
    return ans

def classify(lo,hi):
    occupied = [(i,i+a,i+b-1) for i,(a,b) in enumerate(zip(lo,hi),1) if b>a]
    connected = all(k==i+1 and max(a,c)<=min(b,e)
                    for (i,a,b),(k,c,e) in zip(occupied,occupied[1:]))
    diags = sum(a==i for i,a,b in occupied)
    if not connected or diags!=2:
        return connected,diags,None
    shift = occupied[0][0]-1
    S = [a-shift for i,a,b in occupied[:-1]]
    E = [b-shift for i,a,b in occupied[:-1]]
    _,a,b = occupied[-1]
    assert S[-1]==len(S) and a-shift==len(S)+1
    return True,2,walk_linear(S,E,b-a+1)

def upper_interval(lo):
    rows = [()]
    for i,(a,b) in enumerate(zip(lo,lam)):
        rows = [s+(v,) for s in rows
                for v in range(a,1+(b if not i else min(b,max(0,s[-1]-1))))]
    return rows

endpoints = upper_interval(mu)
assert len(endpoints)==2414 and len(set(endpoints))==2414
stats = Counter()
least = {}
for lo in endpoints:
    states = upper_interval(lo)
    ids = {s:j for j,s in enumerate(states)}
    sweeps = [[(j,ids[p]) for j,s in enumerate(states) if s[i]>lo[i]
               and (p:=s[:i]+(s[i]-1,)+s[i+1:]) in ids] for i in range(len(lo))]
    c = [1]+[0]*(len(states)-1)
    log = [0]*len(states)
    for k in range(1,sum(lam)-sum(lo)+1):
        g = c.copy()
        for edges in sweeps:
            for j,i in edges:
                g[j] += g[i]
        c = [b-a for a,b in zip(c,g)]
        weight = (1 if k%2 else -1)*(D//k)
        log = [a+weight*b for a,b in zip(log,c)]
    for hi,num in zip(states[1:],log[1:]):
        connected,diags,expected = classify(lo,hi)
        if expected is not None:
            assert num==expected,(lo,hi,num,expected)
        assert num>0 if connected else num==0,(lo,hi,num)
        key = (diags,connected)
        stats[key] += 1
        if connected and (diags not in least or num<least[diags][0]):
            least[diags] = (num,lo,hi)
print("All proper subintervals of the w=5 two-cell example:",sum(stats.values()))
print("Counts by (diagonal cells, connected):",sorted(stats.items()))
for k,(num,lo,hi) in sorted(least.items()):
    print("minimum positive [t] with",k,"diagonal cells:",Fraction(num,D),
          "lambda",tuple(x for x in hi if x),"mu",tuple(x for x in lo if x))
print("Independent walk certificates matched on",stats[2,True],"connected two-diagonal intervals.")
```
