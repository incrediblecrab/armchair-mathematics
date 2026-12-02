```python
from functools import cache
from itertools import combinations, product
from collections import defaultdict
from math import comb
from fractions import Fraction
import numpy as np

# Interpolate only quantities with proved degree bounds. Q also includes
# formal integer evaluations; the counting argument applies at prime powers.
Q = np.arange(2, 18, dtype=np.int64)
one = np.ones_like(Q)
supports = (7, 56, 9, 18, 36)  # row-major coordinates
exps = list(product(range(3), range(3), range(2), range(2), range(2)))
sizes = (16, 3, 3, 2, 2, 2)

def bits(m):
    return [i for i in range(m.bit_length()) if m >> i & 1]

def subsets(m):
    while m:
        yield m
        m = (m-1) & m

# Count rational U by the labeled rank table of the coordinate axes modulo U.
# Use a normalized quotient matrix, or its dual, whichever has rank <= 3.
# In a plane with <=5 occupied points, an unoccupied point lies on at
# most two occupied secants: three such secants would need six endpoints.
@cache
def catalog(d, k):
    full = (1 << d)-1
    if k > d-k:
        return [(tuple(m.bit_count()-(d-k)+R[full ^ m] for m in range(full+1)), w)
                for R,w in catalog(d,d-k)]
    if not k:
        return [((0,)*(1 << d), one)]
    ans = []
    for piv in combinations(range(d), k):
        rem = tuple(j for j in range(d) if j not in piv)
        order = piv+rem
        perm = [sum(1 << order.index(j) for j in bits(m)) for m in range(full+1)]
        def grow(R, w, a):
            if a == d:
                ans.append((tuple(R[i] for i in perm),w))
                return
            j = order[a]
            pre = sum(1 << i for i in range(k) if piv[i] < j)
            masks = range(1 << a)
            def branch(ext, factor):
                if ext[pre] == R[pre] and np.any(factor):
                    grow(R + tuple(ext), w*factor, a+1)
            branch(R, 1)  # zero column
            pts = []
            for b in (1 << i for i in range(a)):
                if R[b] and all(R[b|p] == 2 for p in pts):
                    pts.append(b)
                    branch(tuple(R[m|b] for m in masks), Q-1)
            if k == 1:
                return
            def novel(lines, count):
                ext = tuple(r if r == k or (r == 2 and any(m & ~L == 0 for L in lines))
                            else r+1 for m,r in enumerate(R))
                branch(ext,(Q-1)*count)
            if k == 2:
                novel((), Q+1-len(pts))
                return
            lines = sorted({sum(1 << i for i in range(a) if R[p|b|(1 << i)] == 2)
                            for p,b in combinations(pts,2)})
            doubles = [(L,J) for L,J in combinations(lines,2)
                       if not any(p & L & J for p in pts)]
            free = Q*Q+Q+1-len(pts)-len(doubles)
            for pair in doubles:
                novel(pair,1)
            for L in lines:
                single = Q+1-sum(bool(p & L) for p in pts)-sum(L in z for z in doubles)
                novel((L,),single)
                free = free-single
            novel((),free)
        grow(tuple(m.bit_count() for m in range(1 << k)),one,k)
    return ans

@cache
def gaussian(d,h):
    if h == 0 or h == d:
        return one
    return gaussian(d-1,h-1)+Q**h*gaussian(d-1,h)

for d in range(7):
    for k in range(d+1):
        cat = catalog(d,k)
        assert np.array_equal(sum(w for _,w in cat),gaussian(d,k))
        assert all(np.all(w >= 0) for _,w in cat)

edata = []
for e in exps:
    m = sum(1 << i for i,c in enumerate(e) if c)
    edata.append((e,m,[(j,sum(e[i] for i in bits(j))) for j in subsets(m)]))
basis = {e:np.array([np.prod([comb(n,c) for n,c in zip(ns,e)], dtype=np.int64)
                     for ns in exps]) for e in exps}

# In rational dimension d, I indexes supports lying in this rational space.
# U is the exact rational part of a lower flat iff all nonempty subsets of
# its positively selected *external* supports satisfy strict Hall inequalities.
# Those selected vectors are coloops in the resulting restriction.
@cache
def inventory(d,I):
    coords = sorted({a for i in bits(I) for a in bits(supports[i])})
    assert len(coords) <= d
    unions = []
    for j in range(32):
        axes = {a for i in bits(I & j) for a in bits(supports[i])}
        unions.append(sum(1 << coords.index(a) for a in axes))
    inv = {}
    for h in range(d+1):
        profiles = {}
        for R,w in catalog(d,d-h):
            g = tuple(R[a] for a in unions)
            profiles[g] = profiles.get(g,0)+w
        for g,w in profiles.items():
            inside = sum(1 << i for i in bits(I) if not g[1 << i])
            for e,m,tests in edata:
                if m & ~(I ^ inside) or any(g[j] <= s for j,s in tests):
                    continue
                key = (h,inside,e)
                inv[key] = inv.get(key,0)+w
    return tuple((h,J,e,w) for (h,J,e),w in inv.items())

top = (6,31,0)
@cache
def edges(T):
    d,I,b = T
    out = []
    for h,J,e,w in inventory(d,I):
        for l in range(b+1):
            col = sum(e)+l
            p = d+b-h-col
            if p:
                assert p > 0
                out.append(((h,J,col),p,e,w*comb(b,l)))
    return out

# Invert T_st=(-1)^p [p+1]_x. At the root multiply T^{-1} by Z(-x),
# which shortens the last [p+1]_x to [p]_x. Only x^0,x^1,x^2 are needed.
@cache
def invert(T):
    out = np.zeros((3,len(Q),len(exps)),dtype=object)
    if T[0]+T[2] == 0:
        out[0] = 1
        return out
    for low,p,e,w in edges(T):
        term = invert(low)*(w[:,None]*basis[e][None,:])
        if not p % 2:
            term = -term
        for j in range(min(3,p+int(T != top))):
            out[j:] += term[:3-j]
    return out

h0,h1,h2 = invert(top)
A = h0
B = h1-5*A
C = h2-10*A-3*B
vals = np.stack((A,B,C),axis=-1).reshape(sizes+(3,))
assert all(vals[i,0,0,0,0,0,0] == int(q)**15 for i,q in enumerate(Q))

# Each n_i occurs with binomial degree at most dim(V_i)-1: after its
# support enters the rational part, the recursion never selects it externally
# again (reading a flag upwards). The q-degree is <= binom(6,2): a rational
# U of dimension h costs degree at most h(d-h), followed by an h-space flag.
def axis(a, M, i):
    z = np.moveaxis(a,i,0)
    M = np.asarray(M,dtype=object)
    return np.moveaxis((M @ z.reshape(z.shape[0],-1)).reshape(
                       (M.shape[0],)+z.shape[1:]),0,i)

def differences(a, dim=6):
    for i,m in enumerate(a.shape[:dim]):
        a = axis(a,[[(-1)**(u-v)*comb(u,v) if v <= u else 0
                     for v in range(m)] for u in range(m)],i)
    return a

def evaluate(a, grids):
    for i,g in enumerate(grids):
        a = axis(a,[[comb(u,v) for v in range(a.shape[i])] for u in g],i)
    return a

coeff = differences(vals)
dense = evaluate(coeff,[range(2*m-1) for m in sizes])
a,b,c = np.moveaxis(dense,-1,0)
D = b*b-4*a*c
dc = differences(D)
bc = differences(b*b)

def summary(label,z):
    print(label, "positive/zero/negative, origin, minimum:",
          int((z>0).sum()),int((z==0).sum()),int((z<0).sum()),z.flat[0],z.min())

for i,name in enumerate("ABC"):
    summary(name+" Newton coefficients",coeff[...,i])
summary("D Newton coefficients",dc)
if np.all(bc >= 0) and np.all(dc[bc == 0] >= 0):
    print("coefficientwise lower bound for D/B^2:",
          min(Fraction(int(u),int(v)) for u,v in zip(dc.flat,bc.flat) if v>0))
for i in [0,1]:
    summary("D in multiplicities alone at q="+str(i+2),differences(D[i],5))
if np.any(dc<0):
    print("first negative Newton indices:",np.argwhere(dc<0)[:8].tolist())

# Independent rank-selected flag sum (no incidence polynomial inversion).
def flagcheck(q,ns):
    def evalw(w):
        s = list(map(int,w))
        n = q-2
        ans = 0
        for j in range(len(s)):
            ans += comb(n,j)*s[0]
            s = [b-a for a,b in zip(s,s[1:])]
        return ans
    @cache
    def down(T,j):
        a = defaultdict(int)
        for low,p,e,w in edges(T):
            if low[0]+low[2] == j:
                f = 1
                for n,i in zip(ns,e):
                    f *= comb(n,i)
                if f:
                    a[low] += f*evalw(w)
        return a
    @cache
    def flag(T,S):
        if not S:
            return 1
        j = S.bit_length()
        return sum(m*flag(L,S^(1 << (j-1))) for L,m in down(T,j).items())
    out = [0]*3
    for missing in range(16):
        if missing & (missing << 1):
            continue
        S = 31 ^ missing
        out[missing.bit_count()] += sum((-1)**((S^j).bit_count())*flag(top,j)
                                         for j in [0,*subsets(S)])
    return tuple(out)

grid = [0,1,4,16,64,256]
fields = [2,3,5,8,11,17,31,101]
samp = evaluate(coeff,[[q-2 for q in fields]]+[grid]*5)
firsthit = None
best = {}
for i,q in enumerate(fields):
    winner = None
    count = 0
    for r in combinations(range(len(grid)+1),2):
        rows = (r[0],r[1]-1)
        for t in combinations(range(len(grid)+2),3):
            idx = rows+(t[0],t[1]-1,t[2]-2)
            ns = tuple(grid[j] for j in idx)
            a,b,c = map(int,samp[(i,)+idx])
            disc = b*b-4*a*c
            assert min(a,b,c)>0
            if disc<0 and firsthit is None:
                firsthit = (q,ns,(a,b,c),disc)
            if winner is None or disc*winner[1] < winner[0]*b*b:
                winner = (disc,b*b,ns,(a,b,c))
            count += 1
    best[q] = winner
    disc,den,ns,abc = winner
    print("q, symmetry-reduced tests, smallest D/B^2, n, ABC, D:",
          q,count,Fraction(disc,den),ns,abc,disc)

for q,ns in [(2,(17,2,1,5,11)),(3,(17,2,1,5,11)),
             (2,best[2][2]),(3,best[3][2])]+([] if firsthit is None else [firsthit[:2]]):
    abc = flagcheck(q,ns)
    expect = tuple(evaluate(coeff,[[q-2]]+[[n] for n in ns]).flat)
    assert abc == expect
    a,b,c = abc
    print("independent flags: q, n, ABC, D:",q,ns,abc,b*b-4*a*c)
print("first negative-D sample:",firsthit)
```
