```python
from fractions import Fraction as F
from itertools import combinations, product

# w=|t-1/2|. Slice side length is 1+2*e*w, e=-1 or +1.
# An overlap is max(0,min(side,width,(side+width)/2-speed*w)).
# The zero clamp can be omitted inside S: if either overlap is
# nonpositive, the other is at most the longer slice side.
widths = [F(i,8) for i in range(1,17)]
speeds = [F(i,4) for i in range(17)]
half = F(1,2)
profiles = {}
for d,v,e in product(widths,speeds,(-1,1)):
    lines = [(F(1),2*e),(d,0),((1+d)/2,e-v)]
    cuts = {F(0),half}
    for (a,b),(c,f) in combinations(lines,2):
        if b != f:
            w = (c-a)/(b-f)
            if 0 < w < half:
                cuts.add(w)
    profiles[d,v,e] = (lines,cuts)

def pos_integral(x,y,h):
    if x <= 0 and y <= 0:
        return F(0)
    if x >= 0 and y >= 0:
        return h*(x+y)/2
    return h*max(x,y)**2/(2*abs(x-y))

def side(d,v,f,u):  # d on short slice side, f on long side
    l,k = profiles[d,v,-1]
    m,j = profiles[f,u,1]
    if min(d,1)+min(f,1) <= 1:
        return F(0)  # all candidate affine sums minus long side are nonincreasing
    cuts = sorted(k|j)
    vals = [min(a+b*w for a,b in l)+min(a+b*w for a,b in m)-1-2*w for w in cuts]
    return sum(pos_integral(x,y,t-s) for s,t,x,y in zip(cuts,cuts[1:],vals,vals[1:]))

params = list(product(widths,speeds))
best = F(-1)
ties = []
wins = total = 0
for i,(a,p) in enumerate(params):
    for b,q in params[i:]:
        integral = side(a,p,b,q)+side(b,q,a,p)
        ratio = (p*p+q*q+2)*integral**2/(a*b)**2
        n = 1 if (a,p)==(b,q) else 2
        total += n
        wins += n*(ratio>1)
        if ratio > best:
            best, ties = ratio, []
        if ratio == best:
            ties.append((a,b,p,q,integral))
print("ordered tuples",total,"strict wins",wins,"max squared saving/cost",best)
print("maximizers up to coordinate swap:",ties)
```
