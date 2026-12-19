```python
from fractions import Fraction as F
from itertools import combinations
from functools import cache
from math import comb, factorial

def det(rows):
    a = [list(row) for row in rows]
    prev = sign = 1
    for i in range(len(a)-1):
        if not a[i][i]:
            h = next((h for h in range(i+1,len(a)) if a[h][i]), None)
            if h is None:
                return 0
            a[h], a[i] = a[i], a[h]
            sign = -sign
        pivot = a[i][i]
        for h in range(i+1,len(a)):
            for k in range(i+1,len(a)):
                a[h][k] = (pivot*a[h][k]-a[h][i]*a[i][k])//prev
        prev = pivot
    return sign*a[-1][-1]

def inside(b,a):
    return len(b) <= len(a) and all(x <= y for x,y in zip(b,a))

@cache
def pathrow(a,b,h):
    return tuple(comb(x-h+k-b,k-b) if x >= h and k >= b else 0
                 for k,x in enumerate(a,1))

def paths(a,b,t):
    r,s = len(a),len(b)
    fixed = [pathrow(a,i+1-t,h) for i,h in enumerate(b,1)]
    return sum(det(fixed+[pathrow(a,v,1) for v in starts])
               for starts in combinations(range(s+2-t,r+1),r-s))

shapes = [v for k in range(7) for v in combinations(range(6,0,-1),k)]
supers = {b:[x for x in shapes if inside(b,x)] for b in shapes}
checked = 0
for a in shapes:
    if len(a) < 2:
        continue
    valid = [b for b in shapes if len(b)<=len(a)-2 and inside(b,a[1:])]
    z = {b:int(a==b) for b in shapes}
    for t in range(1,5):
        z = {b:sum(z[x] for x in supers[b]) for b in shapes}
        for b in valid:
            n = paths(a,b,t)
            assert n == z[b], (a,b,t,n,z[b])
            checked += 1
print("free-source nonintersecting-path determinants vs. definition, t=1..4:",checked)

def lin(values):
    out = F(0)
    for d in range(1,len(values)):
        values = [b-a for a,b in zip(values,values[1:])]
        out += F((-1)**(d-1)*values[0],d)
    return out

pairs = ones = 0
signs = [0,0,0]
for p in range(2,23):
    for r in range(2,p+1):
        # Split the free starts into r-s-1 compulsory baseline slots
        # and a final block with t slots b=r-(t-1),...,r.
        H = lambda u: comb(p-r+u,p-1)
        vals = [0]
        for u in range(p):
            vals.append(vals[-1]+H(u))
        assert (-1)**(r+1)*lin(vals) == F(1,r*comb(p,r))
        ones += 1
        for j in range(1,r):
            for y in range(r-j,p-j+1):
                # Signed two-column minors for ordered pairs from the final block.
                vals = [0]
                hp = hy = 0
                for u in range(p+y):
                    x = H(u)
                    z = comb(y+j-r+u,y-1)
                    vals.append(vals[-1]+x*hy-z*hp)
                    hp += x
                    hy += z
                actual = (-1)**(j+1)*lin(vals)
                expected = F((p-y-2*j)*factorial(p-j-1)*factorial(y+j-1),
                             factorial(p+y))
                assert actual == expected, (p,r,j,y,actual,expected)
                signs[1+(actual>0)-(actual<0)] += 1
                pairs += 1
print("one-source base derivatives:",ones)
print("two-source beta derivatives:",pairs,"(negative, zero, positive):",signs)
```
