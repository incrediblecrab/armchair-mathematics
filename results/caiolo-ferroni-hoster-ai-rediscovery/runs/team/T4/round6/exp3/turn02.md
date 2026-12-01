```python
from collections import Counter, defaultdict
from functools import cache
from fractions import Fraction
from math import comb
import numpy as np
import sympy as S

q = S.Symbol("q")
def poly(v):
    return S.Poly(v, q, domain=S.QQ)
O, I, Q = poly(0), poly(1), poly(q)
p = [Q**j for j in range(11)]
b = [sum(p[:j], O) for j in range(11)]
half = S.Rational(1, 2)

def dim(T):
    return T[0]+T[1]

def flat(T):
    a,m,e = T
    return m == 0 or m >= 3 or (m,e) == (2,1)

@cache
def covers(T):
    a,m,e = T
    C = {}
    if a:
        C[a-1,m,e] = p[m]*b[a]
    if m:
        h = m//2
        iso = b[m-1] if m%2 else b[m-1]+e*p[h-1]
        if not iso.is_zero:
            C[a+1,m-2,e] = iso
        for f in (1,-1):
            v = (p[m-1]+(f*p[h] if m%2 else -e*p[h-1]))*half
            if not v.is_zero:
                C[a,m-1,f] = v
    return C

@cache
def inside(T):
    level, proper = {T:I}, {}
    for c in range(1,dim(T)+1):
        more = defaultdict(lambda: O)
        for U,n in level.items():
            for V,v in covers(U).items():
                more[V] += n*v
        level = {V:n.exquo(b[c]) for V,n in more.items()}
        proper.update((V,n) for V,n in level.items() if flat(V))
    return proper

@cache
def fh(T):
    r = dim(T)
    if not r:
        return (I,), (I,)
    F, corr = [O]*(r+1), [O]*(r+1)
    for U,n in inside(T).items():
        c = r-dim(U)
        for j,v in enumerate(fh(U)[0]):
            w = ((-1)**c)*n*v
            corr[j+c] += w
            for k in range(c+1):
                F[j+k] -= w
    H = [f+h for f,h in zip(F,corr)]
    assert H.pop().is_zero and H == H[::-1]
    return tuple(F), tuple(H)

def gamma(T):
    R = list(fh(T)[1])
    D = len(R)-1
    g = []
    for j in range(D//2+1):
        g.append(R[j])
        for k in range(D-2*j+1):
            R[j+k] -= g[-1]*comb(D-2*j,k)
    assert all(v.is_zero for v in R)
    return g

# Independently enumerate projective normals in actual hyperbolic-plus-tail
# coordinates, normalized by setting their first nonzero coordinate to one.
@cache
def normal_counts(s,m,e):
    sq = {j*j%s for j in range(1,s)}
    nu = next(k for k in range(1,s) if k not in sq)
    h = m//2 if m%2 or e == 1 else m//2-1
    counts = np.zeros(s,dtype=np.int64)
    for pivot in range(m):
        size = s**(m-1-pivot)
        for start in range(0,size,65536):
            w = np.arange(start,min(start+65536,size),dtype=np.int64)
            v = [0]*pivot+[1]
            for j in range(m-1-pivot):
                v.append(w%s)
                w = w//s
            norm = np.zeros(len(w),dtype=np.int64)
            for j in range(h):
                norm += v[2*j]*v[2*j+1]
            if m%2:
                norm += (1 if e == 1 else nu)*v[-1]**2
            elif e == -1:
                norm += v[-2]**2-nu*v[-1]**2
            counts += np.bincount(norm%s,minlength=s)
    C = Counter()
    for val,n in enumerate(counts):
        if not n:
            continue
        if not val:
            C[1,m-2,e] += int(n)
        else:
            f = e*(1 if val in sq else -1)
            if not m%2 and (s-1) not in sq:
                f = -f
            C[0,m-1,f] += int(n)
    return dict(C)

for s in (3,5):
    for m in range(1,11):
        for e in (1,-1):
            want = {V:int(n.eval(s)) for V,n in covers((0,m,e)).items()}
            assert normal_counts(s,m,e) == want, (s,m,e)
print("Explicit projective normals matched all 40 nonsingular representative tables.",flush=True)

# Theorem 4.9 provides an independent finite-field check of the Chow recursion.
@cache
def rank_group(T,s,j):
    return [(U,int(n.eval(s))) for U,n in inside(T).items() if dim(U)==j]

@cache
def flag(T,s,mask):
    if not mask:
        return 1
    j=mask.bit_length()
    return sum(n*flag(U,s,mask^(1<<(j-1))) for U,n in rank_group(T,s,j))

def flag_gamma(T,s):
    r = dim(T)
    L = 1<<(r-1)
    h = [flag(T,s,mask) for mask in range(L)]
    for j in range(r-1):
        for mask in range(L):
            if mask & (1<<j):
                h[mask] -= h[mask^(1<<j)]
    g = [0]*((r-1)//2+1)
    for A in range(L//2):
        if not A&(A<<1):
            g[A.bit_count()] += h[(L-1)^A]
    return g

for r in range(7,11):
    d = (r-1)//2
    for e in ((1,) if r%2 else (1,-1)):
        T = (0,r,e)
        g = gamma(T)
        for s in (3,5):
            assert [v.eval(s) for v in g] == flag_gamma(T,s)
        # Try the same interior separators at every rank. Report the exact
        # minimum signed coefficient after the substitution q=3+z.
        cuts = [Fraction(1,8),Fraction(2,5),Fraction(1)][:d-1]
        test = [g[0]]
        for j,c in enumerate(cuts,1):
            t = -S.Rational(c.numerator,c.denominator)*Q
            val = sum((v*t**i for i,v in enumerate(g)),O)
            test.append((-1)**j*val)
        test.append(g[-1])
        extrema = [(v.degree(), min(v.shift(3).all_coeffs())) for v in test]
        print("rank/type",r,e,"flag checks OK; (degree,min coeff) for signed",
              "G(0), common cuts, leading gamma:",extrema,flush=True)
```
