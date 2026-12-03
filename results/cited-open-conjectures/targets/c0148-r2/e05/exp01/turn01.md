```python
from itertools import permutations, islice, combinations, accumulate
from functools import cache
from fractions import Fraction
from math import comb, factorial
from collections import Counter
import numpy as np
import sympy as sp

mu = (4, 3, 2)
n = sum(mu)
r = n - 1
A = sum(comb(k, 2) for k in mu)
S = sum((i + 1) * k for i, k in enumerate(mu))
cols = tuple(sum(k > j for k in mu) for j in range(mu[0]))
lengths = tuple(j for k in cols for j in range(1, k + 1))
assert (A, S, lengths) == (10, 16, (1, 2, 3, 1, 2, 3, 1, 2, 1))

def partitions(s, cap):
    if not s:
        yield ()
    for k in range(min(s, cap), 0, -1):
        for p in partitions(s-k, k):
            yield (k,) + p

ps = list(partitions(n, n))
N = len(ps)
def conj(p):
    return tuple(sum(k > j for k in p) for j in range(p[0]))

# Standardize (2.3) in reading order. Equal letters are allowed precisely
# across ascents of the inverse permutation.
cells = [(i,j) for i in reversed(range(len(mu))) for j in range(mu[i])]
idx = {c:k for k,c in enumerate(cells)}
triples = [(idx[i,j], idx[i,k], idx.get((i-1,j), n))
           for i,j in cells for k in range(j+1, mu[i])]
desc = [(idx[i,j], idx[i-1,j], sum(row > j for row in mu[i:]))
        for i,j in cells if i]
T = S-n+1
hist = np.zeros((1 << r, A+1, T), dtype=np.int64)
it = permutations(range(n))
while batch := list(islice(it, 20000)):
    W = np.array(batch, dtype=np.int16)
    pos = W.argsort(axis=1)
    mask = np.zeros(len(W), dtype=np.int64)
    for k in range(r):
        mask |= (pos[:,k] > pos[:,k+1]).astype(np.int64) << k
    inv = np.zeros(len(W), dtype=np.int16)
    maj = inv.copy()
    for i,j,k in triples:
        x,y,z = W[:,i], W[:,j], W[:,k] if k<n else n
        inv += (x>y) ^ (x>z) ^ (y>z)
    for i,j,weight in desc:
        maj += weight * (W[:,i] > W[:,j])
    keys = (mask*(A+1) + inv)*T + maj
    hist += np.bincount(keys, minlength=hist.size).reshape(hist.shape)
assert int(hist.sum()) == factorial(n)
for k in range(r):
    for mask in range(1 << r):
        if mask & (1 << k):
            hist[mask] += hist[mask ^ (1 << k)]
Hmon = np.array([hist[sum(1 << (j-1) for j in accumulate(p[:-1]))]
                 for p in ps], dtype=object).reshape(N, -1)

@cache
def pmon(alpha, rho):
    if not rho:
        return int(not alpha)
    k = rho[0]
    return sum(pmon(tuple(sorted((x for x in
                    (alpha[:i]+(v-k,)+alpha[i+1:]) if x), reverse=True)),
                    rho[1:])
               for i,v in enumerate(alpha) if v >= k)

@cache
def character(lam, rho):
    if not rho:
        return int(not lam)
    B = tuple(v+len(lam)-1-i for i,v in enumerate(lam))
    val = 0
    for i,b in enumerate(B):
        c = b-rho[0]
        if c<0 or c in B:
            continue
        bs = sorted(B[:i]+(c,)+B[i+1:], reverse=True)
        nu = tuple(x for j,y in enumerate(bs) if (x:=y-len(B)+1+j))
        val += (-1)**sum(c<x<b for x in B)*character(nu, rho[1:])
    return val

scale = factorial(n)
invmat = scale*sp.Matrix([[pmon(p,t) for t in ps] for p in ps]).inv()
assert all(x.is_Integer for x in invmat)
invmat = np.array([[int(x) for x in row] for row in invmat.tolist()], dtype=object)
Hp = (invmat @ Hmon).reshape(N,A+1,T)
chi = np.array([[character(p,t) for t in ps] for p in ps], dtype=object)

def times_binom(poly, k, constant, shifted):
    out = [0]*(len(poly)+k)
    for j,c in enumerate(poly):
        out[j] += constant*c
        out[j+k] += shifted*c
    return out

# (1.4): on p_rho multiply by (-1)^n prod_i (u^rho_i-1).
num_p = np.zeros((N,A+1,S+1), dtype=object)
for i,rho in enumerate(ps):
    poly = [(-1)**n]
    for k in rho:
        poly = times_binom(poly,k,-1,1)
    for j,c in enumerate(poly):
        num_p[i,:,j:j+T] += c*Hp[i]
M = (chi @ num_p.reshape(N,-1)).reshape(N,A+1,S+1)
assert not np.any(M % scale)
M //= scale

@cache
def pieri(p, strips):
    if not strips:
        return int(not p)
    ans = 0
    for inds in combinations(range(len(p)), strips[0]):
        v = tuple(x-int(i in inds) for i,x in enumerate(p))
        if all(x>=y for x,y in zip(v,v[1:])):
            ans += pieri(tuple(x for x in v if x), strips[1:])
    return ans

m = np.array([pieri(p,cols) for p in ps], dtype=object)
prod = [1]
for L in lengths:
    prod = times_binom(prod,L,1,-1)
assert np.array_equal(M.sum(axis=1), m[:,None]*np.array(prod,dtype=object))
Hedge = chi @ Hp[:,:,0]
assert np.array_equal(scale*M[:,:,0], Hedge[[ps.index(conj(p)) for p in ps]])
assert np.all(M[:,:,0]>=0)
assert np.array_equal(M, (-1)**n*M[:,::-1,::-1])
dom = [i for i,p in enumerate(ps)
       if all(sum(p[:j])<=sum(mu[:j]) for j in range(1,n+1))]
assert dom == [i for i in range(N) if m[i]]
assert all(not np.any(M[i]) for i in range(N) if i not in dom)
print("factorization, edge identity, reciprocity verified; dominated/total:",len(dom),N)
print("column product coefficients:",prod)
print("Pieri multiplicities:",sorted(Counter(m[dom]).items()))

M = M[dom]
m = m[dom]
targets = [ps[i] for i in dom]
L1 = abs(M).sum(axis=(1,2))
print("max ||M_lambda||_1 / multiplicity:",
      max(Fraction(x,y) for x,y in zip(L1,m)))

# Exact division, with a remainder and reciprocity check at each sampled h.
tables = {}
for h in range(1, 21):
    D = h*S + A-n
    co = np.zeros((len(dom),D+n+1),dtype=object)
    for b in range(S+1):
        co[:,b*h:b*h+A+1] += M[:,:,b]
    for _ in range(n):
        co = np.cumsum(co,axis=1)
    assert not np.any(co[:,D+1:])
    co = co[:,:D+1]
    assert np.array_equal(co, co[:,::-1])
    tables[h] = co
print("h=1..10 coefficient counts (positive, zero, negative):",
      tuple(sum(int(np.count_nonzero(op(tables[h],0))) for h in range(1,11))
            for op in (np.greater,np.equal,np.less)))

@cache
def profile8(h,d):
    return sum(c*max(d-b*h,0)**r for b,c in enumerate(prod))

# A chamber vector stores the actual coefficient, the signed error after
# multiplying by 8!, and h^7. Taking the same differences of all three
# gives an effective absolute-error bound valid on the entire chamber.
def chamber(h,d):
    f = tables[h][:,d]
    E = factorial(r)*f - m*profile8(h,d)
    return np.concatenate((f,E,np.array([h**(r-1)],dtype=object)))

counts = {}
worst = Fraction(0)
where = None
first_bad = None
def record(V,order,kind,loc):
    global worst,where,first_bad
    K = len(m)
    f,E,H = V[:K], V[K:2*K], V[-1]
    ctr = counts.setdefault(kind,[0,0,0])
    ctr[0] += int(np.count_nonzero(f>0))
    ctr[1] += int(np.count_nonzero(f==0))
    ctr[2] += int(np.count_nonzero(f<0))
    if first_bad is None and np.any(f<0):
        i = next(i for i,x in enumerate(f) if x<0)
        first_bad = (kind,loc,targets[i],f[i])
    if order == r:
        assert H == 0 and not np.any(E)
        return
    assert H>0
    for i,z in enumerate(E):
        den = H*m[i]
        if abs(z)*worst.denominator > worst.numerator*den:
            worst = Fraction(abs(z),den)
            where = kind,loc,targets[i],z,H

# For d<h the edge identity suffices. Reciprocity reduces the rest to
# h<=d<=8h. For h>=11, write d=vh+s. Boundary s=0..10: degree <=8 in h.
for v in range(1,9):
    for s in (range(11) if v<8 else (0,)):
        arr = [chamber(h,v*h+s) for h in range(11,20)]
        for k in range(r+1):
            record(arr[0],k,"boundary",(v,s,k))
            arr = [y-x for x,y in zip(arr,arr[1:])]

# Gap s=11+i, h=12+i+j: total degree <=8 in nonnegative i,j.
for v in range(1,8):
    grid = [[chamber(12+i+j,v*(12+i+j)+11+i)
             for j in range(r+1-i)] for i in range(r+1)]
    for di in range(r+1):
        row = grid[0]
        for dj in range(r+1-di):
            record(row[0],di+dj,"gap",(v,di,dj))
            row = [y-x for x,y in zip(row,row[1:])]
        grid = [[y-x for x,y in zip(grid[i],grid[i+1])]
                for i in range(len(grid)-1)]
print("actual-coefficient Newton coordinates (positive, zero, negative):",counts)
print("first negative Newton coordinate, not necessarily an actual negative:",first_bad)
print("central bound |8! f - m*profile8| <= C*m*h^7 for h>=11: C =",worst)
print("maximizing chamber coordinate:",where)
print("asymptotic strict-positivity cutoff:",max(11,1+worst.numerator//worst.denominator))

p = (3,3,2,1)
i = targets.index(p)
terms = [(a,b,M[i,a,b]) for a in range(A+1) for b in range(S+1) if M[i,a,b]]
def exact(h,d):
    return sum(c*comb(d-a-b*h+r,r) for a,b,c in terms if d>=a+b*h)
print("comparison target:",p,"multiplicity:",m[i])
for h in (20,100,1000):
    for d in (h,4*h-1,4*h,4*h+1,8*h):
        f = exact(h,d)
        if h in tables:
            assert f == tables[h][i,d]
        E = factorial(r)*f-m[i]*profile8(h,d)
        assert abs(E)*worst.denominator <= worst.numerator*m[i]*h**7
        print("h,d,actual, (8!*actual-leading_numerator)/h^7:",
              h,d,f,Fraction(E,h**7))
```
