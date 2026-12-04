```python
from collections import Counter
from itertools import permutations

# Verify F/C* directly from the six ungrouped matchings as a Laurent
# polynomial identity in independent z=q^h and q. (a,b) denotes ah+b.
def diff(x, y, f):
    return (x[0]-y[0], x[1]-y[1]+f)

def bracket_ratio(num, den):
    c = Counter(num)
    c.subtract(den)
    c[(0,1)] += len(den)-len(num)
    return {p:n for p,n in c.items() if n}

terms = []
theta = ((2,1), (0,2), (0,0))
for a,b,e in permutations((0,1,3)):
    sign = (-1)**sum((a>b, a>e, b>e))
    for j in range(min(e,2)+1):
        nu = ((2,1-e+j), (0,2-j))
        num = [(1,7-a), (1,6-b), (0,7-e),
               diff((1,a),nu[1],1), diff((1,b-1),nu[1],1)]
        den = [diff(nu[0],nu[1],1)]
        for i,k in ((0,0),(0,1),(1,1)):
            f = 2*(k-i)+1
            num.extend((diff(theta[i],nu[k],f), diff(nu[i],theta[k+1],f)))
            den.extend((diff(nu[i],nu[k],f), diff(theta[i],theta[k+1],f)))
        terms.append((sign, (0,1), bracket_ratio(num,den)))

# Subtract q*z*[2]^2*[7]*[2h+2]*[2h+7]/([2h]*[2h+4]).
terms.append((-1, (1,1), bracket_ratio(
    [(0,2),(0,2),(0,7),(2,2),(2,7)], [(2,0),(2,4)])))

keys = sorted(set().union(*(c for _,_,c in terms)))
clear = {p:max(0,-min(c.get(p,0) for _,_,c in terms)) for p in keys}
residual = Counter()
for sign,shift,c in terms:
    poly = {shift:sign}
    for (a,b) in keys:
        for _ in range(clear[a,b]+c.get((a,b),0)):
            new = poly.copy()
            for (u,v),n in poly.items():
                k = (u+a,v+b)
                new[k] = new.get(k,0)-n
            poly = {k:n for k,n in new.items() if n}
    residual.update(poly)
residual = {k:n for k,n in residual.items() if n}
print("Signed branching summands:", len(terms)-1)
print("Nonzero Laurent coefficients after clearing denominators:", len(residual))
assert not residual
print("F = q^(h+1) [2h-1]! [2]^4 [3] [6] [7] [2h+2] [2h+3] [2h+7]^2")
```
