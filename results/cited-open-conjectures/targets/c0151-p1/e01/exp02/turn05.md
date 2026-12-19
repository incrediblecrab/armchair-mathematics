```python
from itertools import combinations, product
from math import factorial
from collections import Counter
import numpy as np
import sympy as sp

# If three disjoint h-intervals retain all weights above the minimum t,
# let D be the h-1 omitted positions. The retained graph is 3-colorable.
# Interlacing and Ando--Lin give s^-(G) >= 2m(retained)/3. Hence
# 4n^2-9s+ >= 6[(2/3)n^2-w'Aw-sum_{i in D} w_i (Aw)_i].
# Apply Motzkin--Straus to u=w-t*1. Every row of A has sum d=2h.
h, n, t = sp.symbols("h n t")
k, d = 4*h-1, 2*h
density_deficit = (sp.Rational(2,3)*n**2 -
                   (sp.Rational(2,3)*(n-k*t)**2 + 2*d*t*(n-k*t) + k*d*t**2))
omitted_cost = (h-1)*t*(n-(k-d)*t)
gap = sp.factor(6*(density_deficit-omitted_cost))
assert sp.expand(gap-2*(h-1)*t*(n-(2*h+1)*t)) == 0
print("minimum-layer certificate, lower bound on 4n^2-9s+:", gap,
      "strict since n >= (4h-1)t. For h=2 any minimum cell can be omitted.", flush=True)

def setup(h):
    k = 4*h-1
    I = np.arange(k)
    dist = (I[:,None]-I) % k
    A = ((dist>=h)&(dist<=k-h)).astype(np.int32)
    J = np.ones_like(A)
    P = 3*np.eye(3,dtype=np.int32)-1
    K, retain = [], []
    def add(M, r=0):
        K.append(M)
        retain.append(r)
    def gram(V, q):
        den = 3*q*q
        add(4*den**2*J-9*(den*A+V@P@V.T)**2)
    add(16*J-27*A)
    add(4*J-9*A)
    arcs = [tuple((i+j)%k for j in range(h)) for i in range(k)]
    for blocks in combinations(arcs, 3):
        covered = set().union(*blocks)
        if len(covered) != 3*h:
            continue
        out = sorted(set(range(k))-covered)
        r = sum(1<<i for i in covered)
        R = np.array([int(i in covered) for i in range(k)],dtype=np.int32)
        # G_R lower-bounds the desired gap, by interlacing as above.
        add(4*J-9*A+3*A*R[:,None]*R, r)
        V = np.zeros((k,3),dtype=np.int32)
        eye = np.eye(3,dtype=np.int32)
        opts = np.vstack([np.zeros((1,3),dtype=np.int32),2*eye,-eye])
        for c, block in enumerate(blocks):
            V[list(block),c] = 2
        configs = product(range(7),repeat=len(out)) if h==3 else ((j,)*len(out) for j in range(7))
        for qs in configs:
            V[out] = opts[list(qs)]
            gram(V,2)
    for T in combinations(range(k),3):
        if not all(A[i,j] for i,j in combinations(T,2)):
            continue
        U = A[:,T]
        degree = U.sum(axis=1)
        for q in range(5):
            V = U*np.where(degree==2,4,q).astype(np.int32)[:,None]
            gram(V,4)
    return A, np.array(K,dtype=np.int32), np.array(retain,dtype=np.int32)

def twolevels(h, K):
    k = 4*h-1
    I = np.arange(k)
    full = K.sum(axis=(1,2))
    col = K.sum(axis=1)
    count = Counter()
    for s in range(1<<k):
        v = tuple((s>>i)&1 for i in range(k))
        if not all(v<=a[j:]+a[:j] for a in (v,v[::-1]) for j in range(k)):
            continue
        z = np.array(v,dtype=np.int64)
        # w=t*1+b*z; coefficients of t^2, 2tb, b^2
        mix = col@z
        top = (K@z)@z
        good = (full>=0)&(top>=0)&((mix>=0)|(mix**2<=full*top))
        count["certified" if good.any() else "open"] += 1
    print("ALL two-level ratios h",h,"dihedral mask orbits",dict(count),flush=True)

for hh in (4,3):
    A, K, retain = setup(hh)
    twolevels(hh,K)

# Exhaust all weight-order cones for the unrestricted 11 cells.
# Each cone is the nonnegative span of its nested prefix indicators.
# For the G_R kernels only: if a prefix lies inside R, all earlier
# prefixes do too. Their entire quadratic contribution is
# 4(sum u)^2-6u'Au >= 0 by Motzkin--Straus, so individual mixed
# coefficients within this initial segment need not be nonnegative.
k = 11
N = 1<<k
ids = np.arange(N,dtype=np.int32)
bits = ((ids[:,None]>>np.arange(k))&1).astype(np.int32)
prefix = [{} for _ in range(N)]
future_row = [0]*N
future_all = [0]*N
ALL = (1<<len(K))-1
for T in range(1,N,2):
    S = ids[((ids&T)==ids)&((ids&1)==1)]
    coeff = bits[S] @ (K @ bits[T]).T
    ok = (coeff>=0) | ((retain&T)==T)
    packed = np.packbits(ok,axis=1,bitorder="little")
    prefix[T] = {int(s):int.from_bytes(row.tobytes(),"little") for s,row in zip(S,packed)}
    for s, mask in prefix[T].items():
        future_row[s] = (ALL if s==T else future_row[s]) & mask
for T in range(N-1,0,-2):
    m = future_row[T]
    for i in range(1,k):
        if not (T>>i)&1:
            m &= future_all[T|(1<<i)]
    future_all[T] = m

counts = Counter()
unresolved = []
def visit(chain, viable, completed_rows):
    T = chain[-1]
    left = k-T.bit_count()
    if viable==0:
        counts["open"] += factorial(left)
        if len(unresolved)<2:
            unresolved.append([(b^a).bit_length()-1 for a,b in zip([0]+chain,chain)])
        return
    if viable & completed_rows & future_all[T]:
        counts["certified"] += factorial(left)
        return
    assert left>0
    rem = (N-1)^T
    while rem:
        one = rem & -rem
        rem -= one
        U = T | one
        m = viable & prefix[U][U]
        for s in chain:
            m &= prefix[U][s]
            if not m:
                break
        visit(chain+[U],m,completed_rows & future_row[U])

# Rotation fixes the largest cell at 0. Do not quotient by reflection.
visit([1],prefix[1][1],future_row[1])
assert sum(counts.values())==factorial(10)
print("11-cell continuous ordered cones, rotation only:",dict(counts),
      "open prefix examples",unresolved,"kernels",len(K),flush=True)
```
