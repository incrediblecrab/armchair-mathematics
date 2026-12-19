```python
from itertools import permutations, combinations
from math import gcd
from functools import reduce
from collections import Counter
import numpy as np
import sympy as sp

basis = np.array([(a,b,c,d) for a,b,c,d in permutations(range(1,16),4)
                  if c != a^b and d not in (a^b,a^c,b^c,a^b^c)], dtype=np.uint16)
L = np.zeros((16,len(basis)),dtype=np.uint16)
for i in range(1,16):
    b = i & -i
    L[i] = L[i^b] ^ basis[:,b.bit_length()-1]
lut = np.zeros((2,256,len(basis)),dtype=np.uint16)
for k in range(2):
    for i in range(1,256):
        b = i & -i
        lut[k,i] = lut[k,i^b] | (np.uint16(1) << L[8*k+b.bit_length()-1])
tr = np.zeros((65536,16),dtype=np.uint16)
for m in range(1,65536):
    b = m & -m
    tr[m] = tr[m^b] | (np.uint16(1) << (np.arange(16,dtype=np.uint16) ^ (b.bit_length()-1)))
def key(B):
    return sum(int(m) << (16*i) for i,m in enumerate(sorted(B)))
def orbit(B):
    M = np.sort(np.array([tr[lut[0,m&255] | lut[1,m>>8]] for m in B]),axis=0)
    v = M[3].astype(np.uint64)
    for i in (2,1,0):
        v = (v << 16) | M[i]
    return np.unique(v)
reps, orbs, known = [], [], {}
def index(B):
    k = key(B)
    if k not in known:
        for i,o in enumerate(orbs):
            j = np.searchsorted(o,np.uint64(k))
            if j < len(o) and int(o[j]) == k:
                break
        else:
            i = len(orbs)
            reps.append(tuple(sorted(B)))
            orbs.append(orbit(B))
        known[k] = i
    return known[k]
index((15,240,3840,61440))
rows = []
for B in reps:
    row = Counter()
    for i in range(16):
        for j in range(i):
            m = (1<<i)|(1<<j)
            row[index(tuple(b^m if (b&m).bit_count()==1 else b for b in B))] += 1
    rows.append(row)
d = len(rows)
Q = sp.Matrix(d,d,lambda i,j:rows[i][j])
s = sp.Matrix([len(o)*24**5//645120 for o in orbs])
assert d == 34 and sum(s)==32432400 and Q.T*s==120*s
K = sp.Matrix.hstack(*Q.T.nullspace())
assert K.shape == (34,2)
def witness(v):
    return K.T*v==sp.zeros(2,1) and s.dot(v)%120 != 0
# Look for a single orbit or a small union/difference of orbit counts.
vectors = []
eye = sp.eye(d)
for i in range(d):
    if witness(eye[:,i]):
        vectors.append(eye[:,i])
if not vectors:
    for i,j in combinations(range(d),2):
        a,b = list(K.row(i)),list(K.row(j))
        if a[0]*b[1]!=a[1]*b[0] or not any(a) or not any(b):
            continue
        t = next(k for k in (0,1) if b[k])
        u = a[t]/b[t]
        v = u.q*eye[:,i]-u.p*eye[:,j]
        if witness(v):
            vectors.append(v)
# Also try unit-weight triples: these may describe a simpler event.
for I in combinations(range(d),3):
    if all(sum(K[i,k] for i in I)==0 for k in (0,1)) and sum(s[i] for i in I)%120:
        vectors.append(sum((eye[:,i] for i in I),sp.zeros(d,1)))
assert vectors
v = min(vectors,key=lambda v:(sum(map(abs,v)),sum(x!=0 for x in v),max(map(abs,v))))
assert Q.row_join(v).rank()==Q.rank()==32
print("Winning orbit statistic (coefficient, representative bit masks, cosets per parity):")
for i in range(d):
    if v[i]:
        print(int(v[i])," ".join(f"{m:04x}" for m in reps[i]),int(s[i]))
print("Forced integer statistic =",s.dot(v)/120)
# Verify a univariate polynomial certificate v in image Q, independent
# of the nullspace calculation. A nonzero constant term is essential.
powers = [v]
while True:
    u = Q*powers[-1]
    P = sp.Matrix.hstack(*powers)
    if P.row_join(u).rank() == P.cols:
        coeff = list(-P.gauss_jordan_solve(u)[0])+[sp.Integer(1)]
        break
    powers.append(u)
x = sp.symbols("x")
f = sum(c*x**i for i,c in enumerate(coeff))
assert coeff[0] and sum((c*w for c,w in zip(coeff,powers+[u])),sp.zeros(d,1))==sp.zeros(d,1)
print("Exact annihilator of the displayed statistic:",sp.factor(f))
print("Quotient rank and augmented rank:",Q.rank(),Q.row_join(v).rank())
```
