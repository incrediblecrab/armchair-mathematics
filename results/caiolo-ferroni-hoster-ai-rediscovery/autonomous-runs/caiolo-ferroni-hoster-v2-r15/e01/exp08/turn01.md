```python
from functools import cache
from fractions import Fraction
from itertools import product, accumulate
from math import comb, prod
import numpy as np

def ranks(s):
    return [i + 1 for i in range(6) if s >> i & 1]

def mask(rs):
    return sum(1 << (r - 1) for r in set(rs) if r)

@cache
def splits(s):
    rs = ranks(s)
    gaps = [b-a for a, b in zip([0]+rs, rs)]
    out = []
    for inc in product(*(range(d+1) for d in gaps)):
        left = list(accumulate(inc))
        out.append((mask(left), mask(b-a for a, b in zip(left, rs))))
    return out

# W[s,k] is the coefficient of flag count alpha(s) in gamma_k (Thm 4.9).
W = np.zeros((64, 4), dtype=object)
for missing in range(32):
    if missing & (missing << 1):
        continue
    t = 63 ^ missing
    for s in range(64):
        if (s & t) == s:
            W[s, missing.bit_count()] += (-1)**((t ^ s).bit_count())

# Contract the direct-sum rank splits, deleting each branch's trailing top.
B = np.zeros((8, 16, 4), dtype=object)
for s in range(64):
    for a, b in splits(s):
        if a.bit_length() <= 4 and b.bit_length() <= 5:
            B[a & 7, b & 15, :] += W[s, :]

@cache
def uniform(n, s):
    rs = ranks(s)
    return prod(comb(n-a, b-a) for a, b in zip([0]+rs, rs))

# For j specified, all-active, labeled lines: count by number h of lines
# on which rank 1 is visited. Such a line contributes n, once.
@cache
def active(s, j):
    if j == 0:
        return (int(s == 0),)
    out = [0]*(j+1)
    if j <= s.bit_length():
        for a, b in splits(s):
            if 0 < a.bit_length() <= 2:
                for h, v in enumerate(active(b, j-1)):
                    out[h + (a & 1)] += v
    return tuple(out)

@cache
def lines(k, n, s):
    return sum(comb(k, j)*sum(v*n**h for h, v in enumerate(active(s,j)))
               for j in range(min(k,s.bit_length())+1))

def block(left, right):
    return (np.array(left, dtype=object) @ B.reshape(8,64)).reshape(16,4).T @ right

def two(m,n):
    return block([uniform(m,s) for s in range(8)],
                 [uniform(n,s) for s in range(16)])

def repeated(k,n):
    return W.T @ np.array([lines(k,n,s) for s in range(64)], dtype=object)

def branches(k,n,l,m):
    return block([lines(k,n,s) for s in range(8)],
                 [lines(l,m,s) for s in range(16)])

def uniform7(n):
    return W.T @ np.array([uniform(n,s) for s in range(64)], dtype=object)

assert list(two(4,5)) == list(uniform7(9))
assert list(repeated(4,2)) == list(uniform7(8))
assert list(branches(2,2,3,2)) == list(two(4,6))

def newton(fun, base, deg):
    shape = tuple(d+1 for d in deg)
    C = np.empty(shape+(4,), dtype=object)
    for i in np.ndindex(shape):
        C[i] = fun(*(a+b for a,b in zip(base,i)))
    for axis,d in enumerate(deg):
        A = np.moveaxis(C,axis,0)
        dif = A.copy()
        for j in range(d+1):
            A[j] = dif[0]
            dif = dif[1:]-dif[:-1]
    return C

def binom(z,j):
    return comb(z,j) if z >= 0 else (-1)**j*comb(j-z-1,j)

def grid(C,base,axes):
    A = C
    for i,(b,xs) in enumerate(zip(base,axes)):
        V = np.array([[binom(x-b,j) for j in range(C.shape[i])]
                      for x in xs],dtype=object)
        A = np.moveaxis(np.tensordot(V,A,axes=(1,i)),0,i)
    return A

def disc(g):
    d,c,b,a = g
    return b*b*c*c-4*a*c**3-4*b**3*d-27*a*a*d*d+18*a*b*c*d

def search(name,fun,base,deg,axes,interpolation_base=None):
    origin = interpolation_base or base
    C = newton(fun,origin,deg)
    vals = grid(C,origin,axes)
    for idx in [tuple(0 for _ in axes),tuple(-1 for _ in axes)]:
        par = tuple(xs[i] for xs,i in zip(axes,idx))
        assert list(vals[idx]) == list(fun(*par))
    best = None
    nonpos = 0
    for idx in np.ndindex(vals.shape[:-1]):
        g = tuple(vals[idx])
        D = disc(g)
        if D <= 0 or min(g) <= 0:
            nonpos += 1
            if nonpos <= 3:
                print("exception",name,tuple(xs[i] for xs,i in zip(axes,idx)),g,D)
        # Compare Delta/(gamma_1*gamma_2)^2 without rounding.
        den = (g[1]*g[2])**2
        if best is None or D*best[1] < best[0]*den:
            best = (D,den,tuple(xs[i] for xs,i in zip(axes,idx)),g)
    print(name,"tested",prod(map(len,axes)),"exceptions",nonpos,
          "min normalized discriminant at",best[2],"gamma",best[3],
          "Delta",best[0],flush=True)

    # Seek a certificate on the entire admissible orthant, not just the grid.
    # In the shifted Newton basis every basis function is nonnegative there.
    if origin != base:
        C0 = newton(fun,base,deg)
        assert np.array_equal(grid(C,origin,[range(b,b+d+1) for b,d in zip(base,deg)]),
                              grid(C0,base,[range(b,b+d+1) for b,d in zip(base,deg)]))
        C = C0
    coeff = [tuple(row) for row in C.reshape(-1,4) if any(row)]
    c0 = coeff[0]
    print("Newton support",len(coeff),"constant row",c0,
          "min coefficients at 0 and leading",min(g[0] for g in coeff),min(g[3] for g in coeff))
    rationals = sorted({Fraction(p,q) for p in range(1,33) for q in range(1,65)},
                       key=lambda z:(z.numerator+z.denominator,z.denominator))
    neg, pos = [], []
    for z in rationals:
        p,q = z.numerator,z.denominator
        def at(g):
            d,c,b,a = g
            return ((-a*p+b*q)*p-c*q*q)*p+d*q**3
        v0 = at(c0)
        if v0 < 0 and all(at(g)<=0 for g in coeff):
            neg.append(z)
        elif v0 > 0 and all(at(g)>=0 for g in coeff):
            pos.append(z)
        pair = next(((u,v) for u in neg for v in pos if u<v),None)
        if pair:
            print("GLOBAL separators (G(-u)<0<G(-v))",name,pair)
            for z in pair:
                p,q = z.numerator,z.denominator
                values = [q**3*d-p*q*q*c+p*p*q*b-p**3*a for d,c,b,a in coeff]
                print(" z",str(z),"integer coefficient range",min(values),max(values),
                      "constant",values[0])
            return
    print("no global pair found;", "negative examples",neg[:3],"positive examples",pos[:3])

big = [64,256,10**3,10**6,10**12]
def axis(start,stop):
    return list(range(start,stop+1))+big

search("two uniform blocks",two,(4,5),(3,4),
       [axis(4,50),axis(5,50)],(5,6))
search("equal lines",repeated,(4,2),(6,6),
       [axis(4,50),axis(2,50)])
search("capped branches",branches,(2,2,3,2),(3,3,4,4),
       [axis(2,12),axis(2,12),axis(3,12),axis(2,12)])
```
