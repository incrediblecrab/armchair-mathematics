```python
from itertools import combinations, product
from functools import lru_cache
from fractions import Fraction as F
import random
import numpy as np
import sympy as sp

# Look for a member of the 51 containing the join of C5 with K2.
# In the complement the seven prescribed vertices induce C5 + 2 isolates.
# Keeping the complement triangle-free forces both partition obstructions:
# R(3,4)=9 and R(3,3)=6. Also verify the obstructions directly below.
rng = random.Random(261021388)
V = range(11)
pairs = list(combinations(V, 2))
full = (1 << 11) - 1
cycle = {(i, j) for i, j in combinations(range(5), 2) if (j-i) in (1,4)}
base = [0]*11
for i,j in cycle:
    base[i] |= 1 << j
    base[j] |= 1 << i

def submasks(s):
    t = s
    while True:
        yield t
        if not t:
            return
        t = (t-1) & s

def independent(H, s):
    while s:
        b = s & -s
        s ^= b
        if H[b.bit_length()-1] & s:
            return False
    return True

alpha7 = [max(t.bit_count() for t in submasks(s) if independent(base,t))
          for s in range(128)]
choices = [s for s in range(128) if independent(base,s) and alpha7[127^s] <= 3]
@lru_cache(None)
def five_masks():
    return tuple(sum(1<<i for i in t) for t in combinations(V,5))

def saturate(H):
    edges = [(i,j) for i,j in pairs if H[i] >> j & 1]
    rng.shuffle(edges)
    for i,j in edges:
        H[i] ^= 1<<j
        H[j] ^= 1<<i
        free = full & ~((1<<i)|(1<<j)|H[i]|H[j])
        if any(independent(H, sum(1<<v for v in t))
               for t in combinations([v for v in V if free>>v&1],3)):
            H[i] |= 1<<j
            H[j] |= 1<<i
    return H

def complement_mask(H):
    return sum(1<<l for l,(i,j) in enumerate(pairs) if not (H[i]>>j&1))

def invariants(H):
    # A cheap heuristic deduplication key only; this is a search, not a census.
    deg = [b.bit_count() for b in H]
    return tuple(sorted((deg[i],tuple(sorted(deg[j] for j in V if H[i]>>j&1)))
                        for i in V))

def sample():
    N = rng.choices(choices,k=4)
    H = base.copy()
    for a,s in enumerate(N,7):
        H[a] = s
        for i in range(7):
            H[i] |= ((s>>i)&1)<<a
    edges = list(combinations(range(7,11),2))
    rng.shuffle(edges)
    for i,j in edges:
        if not H[i]&H[j]:
            H[i] |= 1<<j
            H[j] |= 1<<i
    for u in range(1,16):
        if not independent(H,u<<7):
            continue
        avail = 127
        for i in range(4):
            if u>>i&1:
                avail &= ~N[i]
        if u.bit_count()+alpha7[avail] > 4:
            return
    H = saturate(H)
    T = [full ^ ((1<<i)|H[i]) for i in V]
    if len(set(T)) == 11:
        return H

found = {}
for _ in range(35000):
    H = sample()
    if H is not None:
        found.setdefault(invariants(H),H)
print("distinct invariant keys from prescribed-core search:",len(found),flush=True)

def graph(mask):
    A = np.zeros((11,11),dtype=int)
    for l,(i,j) in enumerate(pairs):
        A[i,j] = A[j,i] = mask>>l&1
    return A

def check(mask):
    A = graph(mask)
    clique = [True]*2048
    omega = [0]*2048
    for s in range(1,2048):
        b = s & -s
        i = b.bit_length()-1
        t = s^b
        adj = sum(int(A[i,j])<<j for j in V)
        clique[s] = clique[t] and not (t & ~adj)
        omega[s] = max(omega[t],1+omega[t&adj])
    sat = all(any(all(A[i,x] and A[j,x] for x in tri)
                  and all(A[x,y] for x,y in combinations(tri,2))
                  for tri in combinations(set(V)-{i,j},3))
              for i,j in pairs if not A[i,j])
    splits = [sum(omega[s]<=p and omega[full^s]<=4-p for s in range(2048))
              for p in (1,2)]
    twins = len({tuple(row) for row in A}) != 11
    return omega[-1],sat,splits,twins

def dual(A,steps=1100):
    # PSD trace-one X supported on diagonal and edges gives k >= <J,X>.
    Z = np.eye(11)/11
    U = np.zeros_like(Z)
    I = np.eye(11)
    S = I+A
    for _ in range(steps):
        X = S*(Z-U+0.12)
        X += I*((1-X.trace())/11)
        e,R = np.linalg.eigh(X+U)
        Z = (R*e.clip(0))@R.T
        U += X-Z
    return X

masks = [complement_mask(H) for H in found.values()]
if not masks:
    masks = [0x7e2d7dc76eeeef]
ranked = sorted(((dual(graph(m)).sum(),m) for m in masks),reverse=True)
print("theta estimates, top five:",[(hex(m),round(float(k),8)) for k,m in ranked[:5]])
est,mask = ranked[0]
print("template",hex(mask),"omega, saturated, split counts, twins:",check(mask))
A = graph(mask)
X = dual(A,4000)
B = sp.Matrix(np.rint(X*10**7).astype(int).tolist())
shift = 1
while True:
    Z = B+shift*sp.eye(11)
    minors = [Z[:i,:i].det(method="bareiss") for i in range(1,12)]
    if min(minors)>0:
        break
    shift *= 2
assert all(not Z[i,j] for i,j in pairs if not A[i,j])
klo = F(int(sum(Z)),int(sp.trace(Z)))
print("exact dual lower bound on every feasible k:",klo,"shift:",shift,flush=True)

# Enumerate unlabeled partitions on the core, allowing unused colors.
def parts(prefix):
    if len(prefix)==7:
        yield prefix
    else:
        for j in range(min(3,max(prefix)+1)+1):
            yield from parts(prefix+(j,))
ps = list(parts((0,)))
# The pentagon in A is the complement of the originally specified pentagon.
order = (0,2,4,1,3,5,6)
corepairs = list(combinations(range(7),2))
C = np.array([[-5 if p[i]==p[j] and A[order[i],order[j]]
               else 1 if p[i]!=p[j] and not A[order[i],order[j]]
               else 0 for i,j in corepairs] for p in ps],dtype=np.int64)
print("core labelings up to permutation:",len(ps))
if all(A[order[i],order[j]] == int(i>=5 or j>=5 or j-i in (1,4))
       for i,j in corepairs):
    survivors = []
    for b in range(24,56):
        for c in range(12,46):
            w5 = [100,100,b,c,b]
            m5 = sum(w5[i]*w5[(i+1)%5] for i in range(5))
            t = round(F(sum(w5)**2-2*m5,sum(w5)))
            w = w5+[t,t]
            prod = np.array([w[i]*w[j] for i,j in corepairs],dtype=np.int64)
            score = int((C@prod).max())
            if score >= 0:
                continue
            m = sum(int(A[order[i],order[j]])*int(v) for (i,j),v in zip(corepairs,prod))
            delta = F(2*m,sum(w)**2)
            excess = (1-1/klo)*delta-F(9,16)
            if excess>0:
                survivors.append((min(excess,F(-score,sum(w)**2)),excess,score,w))
    print("grid points failing both whole-bag screens on limiting core:",len(survivors))
    if survivors:
        _,exc,score,w = max(survivors)
        L = 1
        while True:
            W = [1]*11
            for i,v in zip(order,w):
                W[i] = v*L
            n = sum(W)
            m = sum(W[i]*W[j] for i,j in pairs if A[i,j])
            excess = (1-1/klo)*F(2*m,n*n)-F(9,16)
            scoreub = score*L*L+4*sum(w)*L+6
            if excess>0 and scoreub<0:
                break
            L *= 2
        print("positive-bag survivor:",W,"n,m",n,m,"density screen excess >=",excess,
              "max whole-bag h-5f <=",scoreub,"core maximum",score,flush=True)
        M = sp.Matrix(A.tolist())*sp.diag(*W)
        poly = M.charpoly().as_poly()
        intervals = poly.intervals(eps=sp.Rational(1,10**9))
        lo=hi=sp.S.Zero
        for (a,b),mult in intervals:
            if b>0:
                assert a>=0
                lo += mult*a*a
                hi += mult*b*b
        D = sp.Rational(9,16)*n*n
        print("quotient factors:",poly.factor_list())
        print("positive root multiplicities and isolators:",[(ab,mul) for ab,mul in intervals if ab[1]>0])
        print("floor lower, ceil upper for 9n^2/16-s+:",sp.floor(D-hi),sp.ceiling(D-lo))
```
