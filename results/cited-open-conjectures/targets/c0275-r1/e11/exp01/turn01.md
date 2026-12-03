```python
from itertools import combinations
from functools import lru_cache
from collections import Counter, defaultdict
from math import comb
import numpy as np

def cross(a, b):
    return tuple(a[(i+1)%3]*b[(i+2)%3] - a[(i+2)%3]*b[(i+1)%3] for i in range(3))

def meet(a, b, c, d):
    p = cross(cross(a, b), cross(c, d))
    assert p[2]
    return p if p[2] > 0 else tuple(-x for x in p)

def sg(x):
    return (x > 0) - (x < 0)

def alt(t):
    return (-1)**sum(x > y for i,x in enumerate(t) for y in t[i+1:])

def mask(t):
    return sum(1 << x for x in t)

def subsets(s):
    u = s
    while True:
        yield u
        if not u:
            break
        u = (u-1) & s

# Non-Pappus seed; add u=+D and v=-X before the generic height lift.
A,B,C,D,E,F = [(x,y,1) for x,y in [(0,0),(1,0),(3,0),(0,1),(2,1),(7,1)]]
points = [A,B,C,D,E,F,meet(A,E,B,D),meet(A,F,C,D),meet(B,F,C,E)]
seed = {t: sg(sum(x*y for x,y in zip(cross(points[t[0]],points[t[1]]),points[t[2]])))
        for t in combinations(range(9),3)}
assert seed[6,7,8] == 0
seed[6,7,8] = 1
labels = "ABCDEFXYZuv"
n = len(labels)
src = (*range(9),3,6)
I = (1 << n)-1
g = 1 << n

@lru_cache(None)
def chi3(t):
    u = tuple(src[x] for x in t)
    return 0 if len(set(u)) < 3 else (-1)**t.count(10)*alt(u)*seed[tuple(sorted(u))]

@lru_cache(None)
def chi4(t):
    if len(set(t)) < 4:
        return 0
    u = tuple(sorted(t))
    if u[-1] == n:
        return alt(t)*chi3(u[:-1])
    for j in range(4):
        c = (-1)**(3-j)*chi3(u[:j]+u[j+1:])
        if c:
            return alt(t)*c
    return 0

def gp(m, s, chi):
    count = 0
    for a in combinations(range(m),s-1):
        for b in combinations(range(m),s+1):
            vals = {(-1)**j*chi(a+(x,))*chi(b[:j]+b[j+1:]) for j,x in enumerate(b)} - {0}
            assert len(vals) != 1, (a,b,vals)
            count += 1
    return count

def make_om(m, s, chi):
    U = (1 << m)-1
    bases = [mask(t) for t in combinations(range(m),s) if chi(t)]
    ranks = [max((a & b).bit_count() for b in bases) for a in range(U+1)]
    atoms = set()
    for t in combinations(range(m),s-1):
        v = [chi(t+(i,)) for i in range(m)]
        p = mask(i for i,x in enumerate(v) if x > 0)
        h = mask(i for i,x in enumerate(v) if x < 0)
        if p|h:
            atoms.update(((p,h),(h,p)))
    cov = {(0,0)}
    queue = [(0,0)]
    for p,h in queue:
        z = U ^ (p|h)
        if z:
            for a,b in atoms:
                y = (p | (z&a),h | (z&b))
                if y not in cov:
                    queue.append(y)
                    cov.add(y)
    return ranks,cov

def flats(U,R):
    return [K for K in range(U) if all(R[K | (1<<i)] > R[K]
            for i in range(U.bit_length()) if not (K >> i) & 1)]

def audit_central(U,R,cov,K):
    J = U ^ K
    d = R[U]-R[K]
    cells = [(a,b,J^(a|b)) for a,b in cov if (a|b) and not (a|b)&K]
    topes = sorted(a for a,b,z in cells if z == 0)
    counts = Counter()
    witnesses = 0
    for P in topes:
        faces = [(z,(-1)**(d-1-(R[K|z]-R[K]))) for a,b,z in cells if not (a&~P or b&P)]
        witnesses += sum(z.bit_count() > R[K|z]-R[K] for z,_ in faces)
        for T in topes:
            S = P^T
            got = sum(w for z,w in faces if not z&S)
            kind = "diag" if S == 0 else "anti" if S == J else "other"
            want = {"diag":1,"anti":(-1)**(d-1),"other":0}[kind]
            assert got == want, (K,P,T,got,want)
            counts[kind] += 1
    return d,counts,witnesses

print("full chirotope GP checks:",gp(n,3,chi3),gp(n+1,4,chi4))
R,Ncov = make_om(n,3,chi3)
H,Mcov = make_om(n+1,4,chi4)
Ks = flats(I,R)
stats = defaultdict(Counter)
for K in Ks:
    d,counts,w = audit_central(I,R,Ncov,K)
    stats[d].update(counts)
    stats[d].update(minors=1,dependent_zero_face_incidents=w)
print("central filter in all proper-flat contractions:",{d:dict(c) for d,c in sorted(stats.items())})
print("central filter in homogenization:",audit_central(I|g,H,Mcov,0))

U = I|g
for a,b in Mcov:
    if a & g:
        z = U^(a|b)
        assert z.bit_count() == H[z]
topes = sorted(a for a,b in Mcov if (a|b)==U and a&g)
below = {P:[(U^(a|b),3-H[U^(a|b)]) for a,b in Mcov
            if (a|b) and not (a&~P or b&P)] for P in topes}
bounded = [P for P in topes if all(not z&g for z,_ in below[P])]
print("feasible, bounded, bounded f-vector multisets:",
      len(topes),len(bounded),dict(Counter(tuple(sum(k==j for z,k in below[P]) for j in range(4))
                                          for P in bounded)))

# Construct W from individual common faces, V from Hamming distance.
# Compare every integer polynomial coefficient, not just evaluations in q.
shape = (len(bounded),len(topes))
W = [np.zeros(shape,dtype=np.int64) for _ in range(n+7)]
V = [np.zeros((len(topes),len(topes)),dtype=np.int64) for _ in range(n+1)]
for j,Q in enumerate(topes):
    for k,T in enumerate(topes):
        V[(Q^T).bit_count()][j,k] = 1
    for i,P in enumerate(bounded):
        S = P^Q
        h = S.bit_count()
        for z,dim in below[P]:
            if not S&~z:
                for u in range(dim+1):
                    W[h+2*u][i,j] += (-1)**(h+dim-u)*comb(dim,u)
WV = [np.zeros(shape,dtype=np.int64) for _ in range(len(W)+len(V)-1)]
for i,x in enumerate(W):
    if x.any():
        for j,y in enumerate(V):
            if y.any():
                WV[i+j] += x @ y
Id = np.array([[int(P==T) for T in topes] for P in bounded],dtype=np.int64)
for k,c in enumerate(WV):
    e = (-1)**(k//2)*comb(3,k//2) if k in (0,2,4,6) else 0
    assert np.array_equal(c,e*Id),k
print("exact bounded-row polynomial identities:",shape[0]*shape[1],
      "nonzero diagonal coefficients:",[(k,int(c[0,topes.index(bounded[0])])) for k,c in enumerate(WV) if c.any()])

# Full determinant: singleton exponents from the one-variable 2-by-2 blocks.
# Independent mixed-weight check by elimination over a prime field.
index = set(topes)
fac = [sum((P^(1<<i)) in index for P in topes)//2 for i in range(n)]
prime = 1000003
weights = list(range(2,n+2))
def detmod(a):
    a = a.copy()
    det = 1
    for j in range(len(a)):
        piv = next((i for i in range(j,len(a)) if a[i,j]),None)
        if piv is None:
            return 0
        if piv != j:
            a[[j,piv]] = a[[piv,j]]
            det = -det
        p = int(a[j,j])
        det = det*p % prime
        f = a[j+1:,j]*pow(p,-1,prime) % prime
        a[j+1:,j:] = (a[j+1:,j:]-f[:,None]*a[j,j:]) % prime
    return det
mon = [1]*(I+1)
for s in range(1,I+1):
    bit = s & -s
    mon[s] = mon[s^bit]*weights[bit.bit_length()-1] % prime
actual = detmod(np.array([[mon[P^T] for T in topes] for P in topes],dtype=np.int64))
pred = 1
for b,h in zip(weights,fac):
    pred = pred*pow(1-b*b,h,prime) % prime
assert actual == pred
print("full V singleton exponents:",fac,"mixed-weight determinant mod",prime,":",actual)

# Whitney subset expansion of the characteristic polynomial, also valid for loops.
def invariants(S,rank):
    s = rank(S)
    const = deriv = 0
    for A in subsets(S):
        k = s-rank(A)
        eps = (-1)**A.bit_count()
        const += eps*(k==0)
        deriv += eps*k
    return (-1)**s*const, ((-1)**(s-1)*deriv if s else 0)

lambdas = {}
for K in Ks:
    mu,_ = invariants(K,lambda a:a.bit_count()-R[K]+R[K^a])
    _,beta = invariants(I^K,lambda a:R[K|a]-R[K])
    if mu*beta:
        lambdas["".join(v for i,v in enumerate(labels) if (K>>i)&1) or "empty"] = mu*beta
rhs = sum(((n-(0 if k=="empty" else len(k)))-1)*v for k,v in lambdas.items())
lhs = 3*len(bounded)
assert rhs == lhs
print("published nonzero exponents:",lambdas,"half-degrees, faces vs matroid:",lhs,rhs)
```
