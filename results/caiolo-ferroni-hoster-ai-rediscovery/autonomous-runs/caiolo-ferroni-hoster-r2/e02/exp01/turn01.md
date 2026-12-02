```python
from itertools import product, combinations_with_replacement
from functools import cache
from fractions import Fraction
from math import comb
from collections import Counter
import numpy as np
import sympy as sp

def C(n, k):
    return comb(n, k) if 0 <= k <= n else 0

@cache
def gaussian(n, k, q):
    if not 0 <= k <= n:
        return 0
    if k == 0 or k == n:
        return 1
    return gaussian(n-1, k-1, q) + q**k * gaussian(n-1, k, q)

@cache
def side(key):
    q, n, mark = key

    # Count lower flats in a fixed upper flat; membership bits refer to p.
    def factor(kind, D, B, d, b):
        if d > D or b > B:
            return 0
        if kind == 'P':
            total = gaussian(D, d, q)
            through = gaussian(D-1, d-1, q) if B else 0
        else:
            if d == 3:
                return int(D == 3 and B == b)
            N = n if D == 3 else D
            total = C(N, d)
            through = C(N-1, d-1) if B else 0
        return through if b else total-through

    def types(kind):
        marked = int(kind == mark)
        return [(d,b) for d in range(4) for b in range(marked+1)
                if factor(kind, 3, marked, d, b)]

    states = [(d,b,e,c) for d,b in types('P') for e,c in types('U')
              if d+e <= 4 or (d,e) == (3,3)]
    data = []
    for d,b,e,c in states:
        top = (d,e) == (3,3)
        rank = 5 if top else d+e
        # Does deleting p drop the rank of this flat?
        coloop = not top and ((b and d == 1) or (c and (e < 3 or n == 3)))
        data.append((rank, b+c, bool(coloop)))
    sub = np.array([[factor('P',D,B,d,b)*factor('U',E,A,e,c)
                     for d,b,e,c in states] for D,B,E,A in states], dtype=np.int64)
    assert np.all(sub.diagonal() == 1)
    return data, sub

def blocks(a, b):
    left, L = side(a)
    right, R = side(b)
    ix = [[] for _ in range(10)]
    for i,(r,p,c) in enumerate(left):
        for j,(s,h,d) in enumerate(right):
            # Canonical lifts to the parallel connection: a p-containing
            # pair survives iff at least one side still spans p after deletion.
            if p == h and not (p and c and d):
                ix[r+s-p].append(i*len(right)+j)
    assert len(ix[0]) == len(ix[9]) == 1
    Z = np.kron(L,R)
    B = {(k,l): Z[np.ix_(ix[k],ix[l])] for k in range(1,10) for l in range(k)}
    expected_atoms = sum(q*q+q+1+n-1 for q,n,_ in (a,b))
    assert int(B[9,1].sum()) == expected_atoms
    return B

def flag_gamma(B):
    # Every partial flag extends to a saturated flag. Bound all nonnegative
    # matrix products before deciding whether int64 suffices.
    bound = np.array([1],dtype=object)
    for k in range(1,10):
        bound = B[k,k-1] @ bound
    dtype = np.int64 if int(bound[0]) < 2**63 else object
    F = {}
    for k in range(1,10):
        f = np.ones((B[k,0].shape[0], 1 << (k-1)), dtype=dtype)
        for l in range(1,k):
            f[:,1<<(l-1):1<<l] = B[k,l] @ F[l]
        F[k] = f
    beta = list(map(int,F[9][0]))
    assert beta[-1] == int(bound[0])
    for bit in (1<<j for j in range(8)):
        for mask in range(256):
            if mask & bit:
                beta[mask] -= beta[mask^bit]
    assert min(beta) >= 0
    g = [0]*5
    for S in range(128):
        if not (S & (S<<1)):
            g[S.bit_count()] += beta[255^S]
    return tuple(g)

def chow(g):
    return tuple(sum(c*C(8-2*j,k-j) for j,c in enumerate(g)) for k in range(9))

def incidence(B):
    # Propositions 4.6-4.7: multiply by (-1)^(e+1)[e+1]_x in the
    # augmented recurrence, and by (-1)^(e+1)[e]_x for the final H* sum.
    F = [np.array([[1]], dtype=object)]
    for k in range(1,10):
        out = np.zeros((B[k,0].shape[0], k+1-int(k==9)),dtype=object)
        for l in range(k):
            e = k-l
            term = (B[k,l] @ F[l]) * (-1)**(e+1)
            for shift in range(e+1-int(k==9)):
                out[:,shift:shift+l+1] += term
        F.append(out)
    return tuple(map(int,F[-1][0]))

t = sp.Symbol('t')
def sturm(coeff):
    p = sp.Poly.from_list(list(reversed(coeff)),t,domain=sp.QQ)
    s = p.sqf_part()
    chain = s.sturm()
    def variations(vals):
        signs = [1 if v>0 else -1 for v in vals if v != 0]
        return sum(a!=b for a,b in zip(signs,signs[1:]))
    vm = variations([f.LC()*(-1)**f.degree() for f in chain])
    vz = variations([f.TC() for f in chain])
    return s.degree(), vm, vz

keys = list(product((2,3,4,8),(3,5,12,32),('P','U')))
samples = {
    ((2,3,'P'),(2,3,'P')),
    ((2,3,'P'),(8,32,'U')),
    ((2,3,'U'),(8,32,'P')),
    ((8,32,'U'),(8,32,'U')),
}
results = {}
hist = Counter()
for a,b in combinations_with_replacement(keys,2):
    B = blocks(a,b)
    g = flag_gamma(B)
    results[a,b] = g
    d,vm,vz = sturm(g)
    marks = ''.join(sorted((a[2],b[2])))
    hist[marks,d,vm,vz] += 1
    if vm-vz < d or (a,b) in samples:
        h = incidence(B)
        assert h == chow(g)
        print('CANDIDATE' if vm-vz < d else 'sample',
              a,b,'gamma',g,'H*',h,'Sturm H* (sqf degree,V(-inf),V(0))',sturm(h),
              flush=True)

print('pairs',len(results),'different quartics',len(set(results.values())))
print('gamma histogram (marks,sqf degree,V(-inf),V(0))', sorted(hist.items()))

# Find a short common sign certificate if one exists on this rational grid.
def scaled(g,z):
    a,b = z.numerator,z.denominator
    return sum(c*a**i*b**(4-i) for i,c in enumerate(g))

grid = sorted({Fraction(-a,b) for a in range(1,17) for b in range(1,97)}
              | {-Fraction(2)**k for k in range(-18,10)})
pos,neg = [],[]
for z in grid:
    values = [scaled(g,z) for g in results.values()]
    if min(values)>0:
        pos.append(z)
    elif max(values)<0:
        neg.append(z)
def cost(z):
    return abs(z.numerator)+z.denominator
triples = []
for m in pos:
    left = [z for z in neg if z<m]
    right = [z for z in neg if z>m]
    if left and right:
        triples.append((min(left,key=cost),m,min(right,key=cost)))
if triples:
    zs = min(triples,key=lambda triple:sum(map(cost,triple)))
    print('common separators',tuple(map(str,zs)))
    print('minimum signed margins (leading, -scaled(z1), scaled(z2), -scaled(z3), constant)',
          (min(g[4] for g in results.values()),
           *(min(sign*scaled(g,z) for g in results.values()) for sign,z in zip((-1,1,-1),zs)),
           min(g[0] for g in results.values())))
else:
    print('no common separating triple on the grid')
```
