```python
from functools import cache
from itertools import accumulate
from math import comb
from sympy import ZZ
from sympy.polys.rings import ring

R, q, t = ring("q,t", ZZ)
one, zero = R.one, R.zero

def tableau_F(r):
    n = 3*r
    @cache
    def visit(shape, last):
        i = sum(shape)
        j = shape[last]
        m = shape.count(j)
        w = 1 - t**m
        if i == n:
            return w
        ans = zero
        for row in range(3):
            c = shape[row] + 1
            if c > r or (row and c > shape[row-1]):
                continue
            new = list(shape)
            new[row] = c
            if c <= j:
                factor = q**(n-i)*w
            elif c == j+1:
                factor = 1 - q**(n-i)*t**m
            else:
                factor = w
            ans += factor * visit(tuple(new), row)
        return ans
    ans = visit((1,0,0), 0)
    visit.cache_clear()
    return ans

@cache
def gauss(n,j):
    if j == 0 or n == j:
        return one
    return gauss(n-1,j-1) + q**j*gauss(n-1,j)

@cache
def poch(j):
    return poch(j-1)*(1-t*q**(j-1)) if j else one

def raising_F(r):
    # Independent extraction of [z^(r,r,r)] Delta_t J_(3r).
    n = 3*r
    f = [one] + [t**j-t**(j-1) for j in range(1,2*r+1)]
    groups = {}
    for b in range(r+1):
        for c in range(r-b+1):
            for a in range(r+c+1):
                alpha = tuple(sorted((r+a+b,r-a+c,r-b-c),reverse=True))
                groups[alpha] = groups.get(alpha,zero) + f[a]*f[b]*f[c]
    ans = zero
    for (x,y,z), w in groups.items():
        ans += w * gauss(n,x)*gauss(n-x,y)*poch(x)*poch(y)*poch(z)
    return ans

def specialize(G,k,p):
    top = max(k*a+b for a,b in G)
    v = [0]*(top+1)
    for (a,b),c in G.items():
        v[k*a+b] += int(c)
    for _ in range(p):
        v = list(accumulate(v))
    assert not any(v[top-p+1:]), "nonexact division"
    while v and v[-1] == 0:
        v.pop()
    return v

ks = (1,2,3,7,17,37)
checked = 0
for r in range(2,7):
    n = 3*r
    T = comb(n,2)
    F = tableau_F(r)
    if r <= 4:
        assert F == raising_F(r), ("independent extraction",r)
    G = F.exquo((1-t)**3)
    at_one = zero
    for (a,b),u in G.items():
        at_one += u*q**a
    predicted = 6*q**(3*r)
    for h in range(1,n+1):
        if h % r:
            predicted *= 1-q**h
    assert at_one == predicted, ("interior numerator",r)
    for k in ks:
        H = specialize(G,k,n-3)
        lo,hi = 3*r*k, k*T+3*r
        assert len(H) == hi+1 and not any(H[:lo]), ("support",r,k)
        interior = H[lo:]
        if min(interior) <= 0:
            i = min(range(len(interior)),key=interior.__getitem__)
            print("NONPOSITIVE",r,k,lo+i,interior[i],flush=True)
        for v in range(k):
            edge = sum(u*comb(v-j+n-4,n-4)
                       for j,u in enumerate((1,2,2,1)) if j <= v)
            assert H[lo+v] == H[hi-v] == edge, ("strip",r,k,v)
        checked += len(interior)
        if r == 2 and k == 2:
            print("r=2 k=2 ascending coefficients from degree",lo,interior,flush=True)
        if k == 17:
            mid = (lo+hi)//2
            print("r,k,support,mid-degree,mid-coefficient,min:",
                  r,k,(lo,hi),mid,H[mid],min(interior),flush=True)
    print("r,terms of exact G:",r,len(G),flush=True)
print("Total supported coefficients tested:",checked)
```
