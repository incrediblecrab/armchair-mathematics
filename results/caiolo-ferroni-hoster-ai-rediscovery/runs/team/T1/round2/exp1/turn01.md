```python
from itertools import product
from functools import cache
from fractions import Fraction
from math import comb

@cache
def compute(k, a, b, c):
    p, q, s = k+a, 6-k+b, 6+c
    def rank(u, v, w):
        return min(7, min(6, min(k, u)+v) + min(6, w))
    # A nonsaturated AB flat has v <= 5; a saturated one has v = q.
    U = (*range(k), p)
    V = sorted(set(range(min(q, 5)+1)) | {q})
    W = (*range(6), s)
    flats = []
    for u,v,w in product(U,V,W):
        r = rank(u,v,w)
        if ((u == p or rank(u+1,v,w)>r) and
            (v == q or rank(u,v+1,w)>r) and
            (w == s or rank(u,v,w+1)>r)):
            flats.append((r,u,v,w))
    flats.sort()
    assert flats[0] == (0,0,0,0) and flats[-1] == (7,p,q,s)

    # Store coefficients of F* for the interval from bottom to each type.
    rows = [(0,0,0,0,(1,))]
    for r,u,v,w in flats[1:]:
        byrank = [[0]*(j+1) for j in range(r)]
        for j,i,l,m,F in rows:
            if j < r and i <= u and l <= v and m <= w:
                n = comb(u,i)*comb(v,l)*comb(w,m)
                for e,y in enumerate(F):
                    byrank[j][e] += n*y
        f = [0]*(r+1)
        for j,row in enumerate(byrank):
            d = r-j
            sign = 1 if d%2 else -1
            for e,y in enumerate(row):
                for h in range(d+1):
                    f[e+h] += sign*y
        rows.append((r,u,v,w,tuple(f)))
    H = f.copy()
    for j,row in enumerate(byrank):
        d = 7-j
        for e,y in enumerate(row):
            H[e+d] += (-1)**d*y
    assert H[7] == 0 and H[:7] == H[6::-1]
    rem = H[:7]
    g = []
    for i in range(4):
        v = rem[i]
        g.append(v)
        for j in range(7-2*i):
            rem[i+j] -= v*comb(6-2*i,j)
    assert not any(rem)
    return tuple(g)

def disc(g):
    d,c,b,a = g
    return b*b*c*c-4*a*c**3-4*b**3*d-27*a*a*d*d+18*a*b*c*d

def ev(g,z):
    n,d = z.numerator,z.denominator
    return sum(t*n**i*d**(3-i) for i,t in enumerate(g))

grid = {(k,a,b,c):compute(k,a,b,c)
        for k in (3,4,5) for a,b,c in product((1,3,9,27),repeat=3)}
for k in (3,4,5):
    rows = [(disc(g),key,g) for key,g in grid.items() if key[0]==k]
    print("k, count, nonpositive D, minimum (D,key,g):",
          k,len(rows),sum(d<=0 for d,_,_ in rows),min(rows))
print("nonpositive gamma entries:",sum(y<=0 for g in grid.values() for y in g))

# Candidate all-size certificate: Newton coefficients at (a,b,c)=(1,1,1).
I = [(i,j,l) for i,j,l in product(range(7),repeat=3) if i+j+l<=6]
coeff = {}
for k in (3,4,5):
    for i,j,l in I:
        row = [0]*4
        for x,y,z in product(range(i+1),range(j+1),range(l+1)):
            w = (-1)**(i+j+l-x-y-z)*comb(i,x)*comb(j,y)*comb(l,z)
            for e,t in enumerate(compute(k,1+x,1+y,1+z)):
                row[e] += w*t
        coeff[k,i,j,l] = tuple(row)
for (k,a,b,c),g in grid.items():
    rebuilt = tuple(sum(coeff[k,i,j,l][e]*comb(a-1,i)*comb(b-1,j)*comb(c-1,l)
                        for i,j,l in I) for e in range(4))
    assert rebuilt == g
print("degree-six Newton reconstruction matches all",len(grid),"grid cubics")
rats = sorted({Fraction(-n,d) for n in range(1,33) for d in range(1,65)},
              key=lambda r:(abs(r.numerator)+r.denominator,r.denominator))
def separators(rows):
    pos = [r for r in rats if all(ev(g,r)>0 for g in rows)]
    neg = [r for r in rats if all(ev(g,r)<0 for g in rows)]
    return next(((u,v) for u in pos for v in neg if u<v),None)
print("grid separators:",separators(list(grid.values())))
active = {key:g for key,g in coeff.items() if any(g)}
sep = separators(list(active.values()))
print("strict separators for all nonzero Newton rows:",sep)
for k in (3,4,5):
    L = [g for key,g in active.items() if key[0]==k]
    print("k, nonzero rows, component minima:",k,len(L),tuple(map(min,zip(*L))))
    if sep:
        u,v = sep
        print("minimum scaled G(u), -G(v):",min(ev(g,u) for g in L),
              min(-ev(g,v) for g in L))
    else:
        print("per-k strict separators:",separators(L))
```
