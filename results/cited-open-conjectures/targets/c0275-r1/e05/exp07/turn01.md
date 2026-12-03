```python
from itertools import combinations
from collections import Counter
from math import comb, prod
import numpy as np
from sympy import nextprime

def parity(t):
    return (-1)**sum(x > y for i,x in enumerate(t) for y in t[i+1:])

def chi(C, t):
    return 0 if len(set(t)) < len(t) else parity(t)*C[tuple(sorted(t))]

def dual(C, n, r):
    D = {}
    for t in combinations(range(n), n-r):
        u = tuple(i for i in range(n) if i not in t)
        D[t] = parity(t+u)*C[u]
    return D

def gp_check(C, n, r):
    for s in combinations(range(n), r-2):
        for a,b,c,d in combinations((i for i in range(n) if i not in s), 4):
            v = (chi(C,s+(a,b))*chi(C,s+(c,d)),
                 -chi(C,s+(a,c))*chi(C,s+(b,d)),
                 chi(C,s+(a,d))*chi(C,s+(b,c)))
            assert min(v) == max(v) == 0 or min(v) < 0 < max(v), (s,a,b,c,d,v)

def subs(m):
    s = m
    while True:
        yield s
        if not s:
            break
        s = (s-1) & m

def mask(t):
    return sum(1 << i for i in t)

def ranks(C, n):
    bases = [mask(t) for t,v in C.items() if v]
    return [max((s & b).bit_count() for b in bases) for s in range(1 << n)]

# Positive homogeneous representatives, in order A,B,C,D,E,F,X,Y,Z,A',B'.
pts = [(0,0,1),(1,0,1),(3,0,1),(0,1,1),(2,1,1),(7,1,1),
       (2,1,3),(21,3,10),(19,2,7),(0,0,1),(1,0,1)]
C = {}
for t in combinations(range(11),3):
    (a,b,c),(d,e,f),(h,i,j) = [pts[k] for k in t]
    z = a*(e*j-f*i)-b*(d*j-f*h)+c*(d*i-e*h)
    C[t] = 1 if t == (6,7,8) else (z > 0)-(z < 0)
gp_check(C,11,3)

# Extend the rank-eight dual by g=[A+,B+,...,A'+,B'+], then dualize.
g = 11
D = dual(C,11,3)
Dext = dict(D)
for s in combinations(range(11),7):
    Dext[s+(g,)] = next((v for i in range(11) if (v := chi(D,s+(i,)))), 0)
L = dual(Dext,12,8)
gp_check(L,12,4)
I = (1 << 11)-1
G = 1 << g
r, R = ranks(C,11), ranks(L,12)
for s in range(I+1):
    assert R[s|G] == 1+r[s] and R[s] == min(s.bit_count(),1+r[s])
assert all(R[mask(t)] == 2 for t in combinations(range(12),2))

# Compute beta of the contraction and mu+ of the dual restriction by
# the subset expansion of the characteristic polynomial.
exps = Counter()
for K in range(I):
    ki = [1 << i for i in range(11) if K >> i & 1]
    ko = [1 << i for i in range(11) if not K >> i & 1]
    if any(r[K|e] == r[K] for e in ko) or any(r[K^e] != r[K] for e in ki):
        continue
    beta = (-1)**(3-r[K]-1)*sum((-1)**s.bit_count()*(3-r[K|s]) for s in subs(I^K))
    mu = (-1)**(K.bit_count()-r[K])*sum(
        (-1)**(K.bit_count()-s.bit_count()) for s in subs(K) if r[s] == s.bit_count())
    exps[len(ko)] += beta*mu
    if K == mask((0,1,2,9,10)):
        print("ABC flat: beta, dual mu+, exponent =", beta, mu, beta*mu)
print("Published exponents:", sorted(exps.items(),reverse=True))
assert exps == {11:13,9:6,8:3,7:8,6:4}

# Cocircuits are +/- chi_L(s,-) for independent triples s.
cc = set()
for s in combinations(range(12),3):
    if R[mask(s)] != 3:
        continue
    v = [chi(L,s+(i,)) for i in range(12)]
    p,m = (mask(i for i,x in enumerate(v) if x == h) for h in (1,-1))
    cc.update(((p,m),(m,p)))
vertices = [(p&I,m) for p,m in cc if p&G]
infty = [(p,m) for p,m in cc if not ((p|m)&G)]
faces = set()
for p,m in vertices:
    z = I^(p|m)
    assert z.bit_count() == R[z] == 3
    # Every feasible face contains a feasible cocircuit. At that vertex
    # the zero set is free, so every partial filling is a face.
    for a in subs(z):
        for b in subs(z^a):
            faces.add((p|a,m|b))
T = sorted(p for p,m in faces if (p|m) == I)
B = [t for t in T if not any((p & ~t) == (m & t) == 0 for p,m in infty)]
n = len(B)
print("Affine face counts by dimension:", sorted(Counter(
    3-R[I^(p|m)] for p,m in faces).items()))
print("Feasible topes, bounded topes:",len(T),n)
assert n == 89

# Every common face below a bounded tope is itself bounded.
counts = np.zeros((n,n,4),dtype=np.int64)
for p,m in faces:
    z = I^(p|m)
    assert z.bit_count() == R[z]
    js = np.array([i for i,t in enumerate(B) if not ((p & ~t)|(m & t))],dtype=int)
    counts[js[:,None],js,3-R[z]] += 1
polys, ids = [], {}
idx = np.zeros((n,n),dtype=int)
for i,t in enumerate(B):
    for j,u in enumerate(B):
        d = (t^u).bit_count()
        c = [0]*7
        for h,num in enumerate(counts[i,j]):
            if num:
                assert d <= 3-h
                for a in range(h+1):
                    c[d+2*a] += int(num)*comb(h,a)*(-1)**(d+h-a)
        key = tuple(c)
        if key not in ids:
            ids[key] = len(polys)
            polys.append(key)
        idx[i,j] = ids[key]
assert np.array_equal(idx,idx.T)

def ev(c,q):
    return sum(v*q**i for i,v in enumerate(c))

def rhs(q):
    return prod(sum(q**(2*i) for i in range(k))**e for k,e in exps.items())

def bareiss(a):
    a = [row[:] for row in a]
    sign = prev = 1
    for k in range(len(a)-1):
        s = next((s for s in range(k,len(a)) if a[s][k]),None)
        if s is None:
            return 0
        if s != k:
            a[k],a[s] = a[s],a[k]
            sign = -sign
        pivot = a[k][k]
        for i in range(k+1,len(a)):
            row, f = a[i], a[i][k]
            for j in range(k+1,len(a)):
                row[j] = (pivot*row[j]-f*a[k][j])//prev
        prev = pivot
    return sign*a[-1][-1]

v3 = [ev(c,3) for c in polys]
det3 = bareiss([[v3[k] for k in row] for row in idx])
print("q=3 actual and RHS mod 7^11:",det3 % 7**11,rhs(3) % 7**11)
print("q=3 integer determinants equal:",det3 == rhs(3),flush=True)

# Full integer polynomial certificate. Each entry has q-degree <=6.
# Tope parity conjugates S_q to S_{-q}, so 268 distinct squares suffice.
# A coefficient bound for the difference comes from the Leibniz expansion
# and the product of the row sums of entry coefficient l1 norms.
degree = 3*n
assert sum((k-1)*e for k,e in exps.items()) == degree
nodes = range(degree+1)
norms = [sum(map(abs,c)) for c in polys]
bound = prod(sum(norms[k] for k in row) for row in idx) + rhs(1)
values = np.array([[ev(c,q) for q in nodes] for c in polys],dtype=np.int64)
targets = [rhs(q) for q in nodes]

# Symmetric minimum-degree order; use row pivoting as a fallback at any
# individual field evaluation where a scheduled pivot vanishes.
zero = ids[(0,)*7]
adj = [set(np.flatnonzero(row != zero).tolist())-{i} for i,row in enumerate(idx)]
active, order = set(range(n)), []
while active:
    k = min(active,key=lambda i:(len(adj[i]),i))
    nb = sorted(adj[k])
    order.append((k,np.array(nb,dtype=int)))
    for i in nb:
        adj[i].update(nb)
        adj[i].difference_update((i,k))
    active.remove(k)

def field_det(a,p):
    det = 1
    for k in range(len(a)):
        piv = np.flatnonzero(a[k:,k])
        if not len(piv):
            return 0
        j = k+int(piv[0])
        if j != k:
            a[[k,j]] = a[[j,k]]
            det = -det
        v = int(a[k,k])
        det = det*v % p
        f = a[k+1:,k]*pow(v,-1,p) % p
        a[k+1:,k+1:] = (a[k+1:,k+1:] - f[:,None]*a[k,k+1:]) % p
    return det

def field_batch(p):
    table = values % p
    a = table[idx]
    det = np.ones(len(nodes),dtype=np.int64)
    bad = np.zeros(len(nodes),dtype=bool)
    for k,v in order:
        piv = a[k,k]
        bad |= piv == 0
        det = det*piv % p
        if len(v):
            inv = np.array([pow(int(x),-1,p) if x else 0 for x in piv],dtype=np.int64)
            edge = a[v,k]
            f = edge*inv % p
            a[v[:,None],v] = (a[v[:,None],v]-f[:,None,:]*edge[None,:,:]) % p
    for j in np.flatnonzero(bad):
        det[j] = field_det(table[:,j][idx],p)
    return det

p, modulus, numprimes = 10**9, 1, 0
while modulus <= bound:
    p = int(nextprime(p))
    assert degree**2 < p and p*p < 2**63
    actual = field_batch(p)
    want = np.array([x % p for x in targets],dtype=np.int64)
    diff = np.flatnonzero(actual != want)
    if len(diff):
        j = int(diff[0])
        print("COUNTEREXAMPLE: q, prime, actual residue, published residue:",
              j,p,int(actual[j]),int(want[j]),flush=True)
        break
    modulus *= p
    numprimes += 1
else:
    print("Full polynomial identity certified: q=0..%d, %d successive primes > 10^9,"
          " last prime %d; CRT product %d bits, coefficient bound %d bits."
          % (degree,numprimes,p,modulus.bit_length(),bound.bit_length()))
```
