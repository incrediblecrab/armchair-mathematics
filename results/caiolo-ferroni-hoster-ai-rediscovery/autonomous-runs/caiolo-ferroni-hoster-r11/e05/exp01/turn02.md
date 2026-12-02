```python
from functools import cache
from itertools import product, combinations_with_replacement
from collections import Counter
from fractions import Fraction
from math import comb, gcd
import numpy as np

# Try to certify infinite size ranges, not just the sampled parameter grid.
# A leaf flag vector is polynomial in n-s or q-2. Its forward differences
# at zero are the coefficient vectors in the nonnegative binomial basis.
def bits(mask):
    return [i+1 for i in range(mask.bit_length()) if mask & (1 << i)]

def normalize(v):
    v = tuple(map(int,v))
    d = gcd(*v)
    return tuple(x//d for x in v) if d > 1 else v

@cache
def gauss(n,k,q):
    if k == 0 or k == n:
        return 1
    return gauss(n-1,k-1,q) + q**k*gauss(n-1,k,q)

@cache
def leafcone(s):
    rows, bases = set(), set()
    for kind, D in [('U',s-1),('P',s*(s-1)//2)]:
        table = []
        for h in range(D+2):
            row = []
            for mask in range(1 << (s-1)):
                n = s+h if kind == 'U' else s
                v = 1
                for j in reversed(bits(mask)):
                    v *= comb(n,j) if kind == 'U' else gauss(n,j,h+2)
                    n = j
                row.append(v)
            table.append(tuple(row))
        for i in range(D+1):
            v = normalize(table[0])
            assert all(x >= 0 for x in v)
            if any(v):
                rows.add(v)
            if i == 0:
                bases.add(v)
            table = [tuple(y-x for x,y in zip(A,B))
                     for A,B in zip(table,table[1:])]
        assert not any(table[0])
    rows = sorted(rows)
    return np.array(rows,dtype=object), tuple(i for i,v in enumerate(rows) if v in bases)

@cache
def splitcounts(mask,a,b):
    R = bits(mask)
    ds = [j-i for i,j in zip([0]+R,R)]
    out = Counter()
    for steps in product(*(range(d+1) for d in ds)):
        i = A = B = 0
        for h,di in zip(R,steps):
            i += di
            j = h-i
            if i > a or j > b:
                break
            if 0 < i < a:
                A |= 1 << (i-1)
            if 0 < j < b:
                B |= 1 << (j-1)
        else:
            out[A,B] += 1
    return tuple((i,j,c) for (i,j),c in out.items())

@cache
def branchcone(a,s,t):
    X,I = leafcone(s)
    Y,J = leafcone(t)
    rows = np.zeros((len(X),len(Y),1 << (a-1)),dtype=object)
    for mask in range(1 << (a-1)):
        for i,j,c in splitcounts(mask,s,t):
            rows[:,:,mask] += c*X[:,i,None]*Y[None,:,j]
    bases = {normalize(rows[i,j,:]) for i,j in product(I,J)}
    rays = sorted({normalize(v) for v in rows.reshape(-1,rows.shape[-1])} -
                  {(0,)*rows.shape[-1]})
    assert bases.issubset(rays)
    return np.array(rays,dtype=object), tuple(i for i,v in enumerate(rays) if v in bases)

@cache
def chainweight(r,mask):
    R = bits(mask)
    p = [(-1)**(r+len(R)+1)]
    for i,(l,h) in enumerate(zip([0]+R,R+[r])):
        e = h-l-(h == r)
        z = [0]*(len(p)+e)
        for j,c in enumerate(p):
            for k in range(e+1):
                z[j+k] += c
        p = z
    assert len(p) == r and p == p[::-1]
    g = []
    for j in range((r-1)//2+1):
        g.append(p[j]-sum(c*comb(r-1-2*i,j-i) for i,c in enumerate(g)))
    return g

@cache
def Ktensor(r,a,b):
    W = np.zeros(((r+1)//2,1 << (a-1),1 << (b-1)),dtype=object)
    for mask in range(1 << (r-1)):
        g = chainweight(r,mask)
        for i,j,c in splitcounts(mask,a,b):
            for h,z in enumerate(g):
                W[h,i,j] += c*z
    return W

def value(p,a,b):
    v = 0
    for i,c in enumerate(p):
        v += c*(-a)**i*b**(len(p)-1-i)
    return v

grid = sorted({Fraction(a,b) for a in range(1,37) for b in range(1,101)})
def certify(layout):
    r,a,b,s,t,u,v = layout
    F,I = branchcone(a,s,t)
    G,J = branchcone(b,u,v)
    coeff = np.array([((F @ W) @ G.T).ravel() for W in Ktensor(r,a,b)],dtype=object)
    base = [i*len(G)+j for i,j in product(I,J)]
    m = (r-1)//2
    # The 0th binomial coefficient of each leaf is 1. Thus the product
    # of four base coefficients has strictly positive weight for every input.
    assert min(coeff[0]) >= 0 and min(coeff[-1]) >= 0
    assert min(coeff[0,base]) > 0 and min(coeff[-1,base]) > 0
    ref = coeff[:,base[0]]
    chambers = [[]]
    for f in grid:
        V = value(ref,f.numerator,f.denominator)
        if V:
            if (V > 0) != (len(chambers)%2 == 1):
                chambers.append([])
            chambers[-1].append(f)
    if len(chambers) != m+1:
        return ('grid missed reference root',len(chambers)), len(F)*len(G)
    sep = []
    for j in range(1,m):
        sign = (-1)**j
        options = sorted(chambers[j],key=lambda f:(f.numerator+f.denominator,f))
        while options:
            f = options.pop(0)
            n,d = f.numerator,f.denominator
            scaled = sign*value(coeff,n,d)
            pos = int(scaled.argmin())
            if scaled[pos] < 0:
                p = coeff[:,pos]
                options = [h for h in options if sign*value(p,h.numerator,h.denominator) >= 0]
            elif min(scaled[base]) <= 0:
                p = coeff[:,next(i for i in base if scaled[i] <= 0)]
                options = [h for h in options if sign*value(p,h.numerator,h.denominator) > 0]
            else:
                sep.append(str(f))
                break
        else:
            return ('no coefficient separator',j), len(F)*len(G)
    return tuple(sep), len(F)*len(G)

def branch_shapes(r):
    return [(a,s,t) for a in range(3,r)
            for s,t in combinations_with_replacement(range(2,a),2) if a < s+t]

L7 = [(7,a,b,s,t,u,v) for (a,s,t),(b,u,v) in combinations_with_replacement(branch_shapes(7),2)
      if 7 < a+b]
L9 = [(9,4,6,2,3,4,4),(9,5,5,3,3,3,4),(9,3,7,2,2,4,5),
      (9,5,7,3,4,4,6),(9,6,6,4,4,3,5),(9,4,7,3,3,3,5),
      (9,3,8,2,2,2,7),(9,6,8,4,5,3,6),(9,7,7,4,4,4,4)]
for r,layouts in [(7,L7),(9,L9)]:
    hist = Counter()
    unsolved = []
    tests = 0
    for layout in layouts:
        result,n = certify(layout)
        hist[result] += 1
        tests += n
        if isinstance(result[-1],int):
            unsolved.append(layout)
        if r == 9:
            print("rank 9",layout,result,"coefficient pairs",n,flush=True)
    print("rank",r,"layouts",len(layouts),"coefficient pairs",tests,
          "separator certificates",dict(hist),"uncertified",unsolved,flush=True)
```
