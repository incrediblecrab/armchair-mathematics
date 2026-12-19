```python
from fractions import Fraction
from functools import lru_cache
from itertools import combinations
from math import comb, factorial
import sympy as sp

def endpoints(m,a,w,q):
    s = a + 2*m + 5-q
    return (tuple(s+w-i for i in range(1,a+1)) + tuple(range(2*m+4,3,-2)) + (3,2,1),
            tuple(s-i for i in range(1,a+1)) + tuple(range(2*m+1,2,-2)))

def generic(m,a,w,q):
    u,b = a+m,m+w+3-q
    return Fraction(4*factorial(u+3)*factorial(b)*(u+3*b+7),factorial(u+b+5))

def choose(x,j):
    return comb(x,j) if 0 <= j <= x else 0

def derivative(vals):
    v = list(vals)
    ans = Fraction()
    for j in range(1,len(vals)):
        v = [y-x for x,y in zip(v,v[1:])]
        ans += Fraction((-1)**(j-1)*v[0],j)
    return ans

def minors(la,mu):
    r = len(la)
    D = {0:1}
    for i in reversed(range(len(mu))):
        choices = [(j,comb(la[j]-mu[i]+j-i-1,j-i-1))
                   for j in range(i+1,r) if la[j]>=mu[i]]
        E = {}
        for mask,v in D.items():
            for j,c in choices:
                if mask>>j&1:
                    continue
                new = mask | 1<<j
                s = (-1)**((mask % (1<<j)).bit_count())
                E[new] = E.get(new,0)+s*c*v
        D = {k:v for k,v in E.items() if v}
    out = {}
    for mask,v in D.items():
        fixed = [i for i in range(r) if mask>>i&1]
        free = tuple(i for i in range(r) if not mask>>i&1)
        out[free] = v*(-1)**sum(j-i for i,j in enumerate(fixed))
    return out

@lru_cache(None)
def free_slope(cols):
    deg = sum(d for d,b in cols)+4
    pairs = list(combinations(range(4),2))
    P = [0]*6
    acc = [0]*4
    vals = []
    for z in range(deg+4):
        v = [choose(z+b,d) for d,b in cols]
        for h,(i,j) in enumerate(pairs):
            P[h] += v[i]*acc[j]-v[j]*acc[i]
        acc = [x+y for x,y in zip(acc,v)]
        if z>=2:
            vals.append(P[0]*P[5]-P[1]*P[4]+P[2]*P[3])
    assert vals[0] == 0
    return derivative(vals)

def path_slope(p):
    la,mu = endpoints(*p)
    r = len(la)
    M = minors(la,mu)
    return sum(v*free_slope(tuple((la[j]-1,la[j]-r+j) for j in js))
               for js,v in M.items()), M

def ideal_check(p):
    la,mu = endpoints(*p)
    cells = [(i,j) for i,x in enumerate(la) for j in range(i+(mu[i] if i<len(mu) else 0), i+x)]
    pos = {c:s for s,c in enumerate(cells)}
    masks = [0]
    for s,(i,j) in enumerate(cells):
        need = sum(1<<pos[c] for c in ((i-1,j),(i,j-1)) if c in pos)
        masks.extend([x | 1<<s for x in masks if x & need == need])
    index = {x:i for i,x in enumerate(masks)}
    edges = [[(i,index[x | 1<<s]) for i,x in enumerate(masks)
              if not (x>>s&1) and (x | 1<<s) in index] for s in range(len(cells))]
    v = [1]+[0]*(len(masks)-1)
    vals = [v[-1]]
    for _ in cells:
        for flow in edges:
            for i,j in flow:
                v[j] += v[i]
        vals.append(v[-1])
    return vals[:4], derivative(vals)

u,b = sp.symbols("u b", integer=True, positive=True)
d = u+b
def fall(x,h):
    return (sp.prod(x-j for j in range(h))/sp.factorial(h)
            if h>=0 else sp.S.Zero)
S = sum((-1)**h*(fall(u+3,3-h)-2*fall(u+3,4-h))*fall(u+h,h)/(d+h+1)
        for h in range(5))
target = (u+1)*(u+2)*(u+3)*(u+3*b+7)/sp.prod(d+j for j in range(1,6))
print("exact symbolic residual:", sp.factor(sp.together(S-target)), flush=True)

known = {(3,2,5,2):Fraction(1,53295),(3,2,5,3):Fraction(4,109395),
         (3,5,2,2):Fraction(11,352716),(3,3,5,3):Fraction(37,2078505),
         (3,5,3,3):Fraction(11,352716),(8,4,6,2):Fraction(1,601080390)}
for p,x in known.items():
    y,M = path_slope(p)
    print("reference",p,"path",y,"generic",generic(*p),"correct",y==x,flush=True)
for p in [(3,2,5,2),(1,2,5,2),(1,2,5,3),(1,3,3,3),(1,4,3,3),(2,2,3,3)]:
    x,M = path_slope(p)
    v,y = ideal_check(p)
    print("ideal",p,v,y,"matches path",x==y,"excess over generic",y-generic(*p),flush=True)

for m in (1,2,3,6):
    for q in (2,3):
        data = []
        for a in range(1,7):
            for w in range(q,9):
                p = (m,a,w,q)
                x,M = path_slope(p)
                data.append((x,generic(*p),len(M)))
        print("m,q",m,q,"cases",len(data),"formula matches",sum(x==y for x,y,_ in data),
              "surviving minors",sorted(set(k for _,_,k in data)),
              "positive",sum(x>0 for x,_,_ in data),flush=True)
for p in [(3,2,5,2),(1,2,3,3),(1,4,6,3),(1,5,3,3)]:
    print("cofactors",p,minors(*endpoints(*p)))
```
