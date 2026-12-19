```python
from collections import Counter
from itertools import permutations
from math import lcm
import random
import numpy as np
import sympy as sp

# Extract a modular certificate using only the relaxed odd-row equations.
basis = np.array([(a,b,c,d) for a,b,c,d in permutations(range(1,16),4)
                  if c != (a^b) and d not in (a^b,a^c,b^c,a^b^c)], dtype=np.uint16)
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
assert d == 34 and sum(s) == 32432400 and Q.T*s == 120*s

# Look for Qw=0, s.w=1 over F_5; change pivot order to find a sparse witness.
A = [list(map(int,Q.row(i)))+[0] for i in range(d)] + [list(map(int,s))+[1]]
def modular(order):
    R = [[row[j]%5 for j in order]+[row[-1]%5] for row in A]
    piv = []
    for j in range(d):
        i = len(piv)
        h = next((h for h in range(i,len(R)) if R[h][j]),None)
        if h is None:
            continue
        R[i],R[h] = R[h],R[i]
        R[i] = [x*pow(R[i][j],-1,5)%5 for x in R[i]]
        for h in range(len(R)):
            if h != i and (c:=R[h][j]):
                R[h] = [(x-c*y)%5 for x,y in zip(R[h],R[i])]
        piv.append(j)
    if any(row[-1] for row in R[len(piv):]):
        return None
    w = [0]*d
    for i,j in enumerate(piv):
        w[order[j]] = R[i][-1]
    return w

order = list(range(d))
w = modular(order)
if w is not None:
    mod = 5
    rng = random.Random(1604)
    for _ in range(400):
        rng.shuffle(order)
        t = modular(order)
        if t.count(0)>w.count(0):
            w = t
else:
    # The previously found affine identity gives a prime-power witness even
    # if reduction modulo 5 alone loses the contradiction.
    v = sp.zeros(d,1)
    v[10],v[0],v[2] = 1,96,-8
    u,params = Q.gauss_jordan_solve(v)
    u = u.subs({x:0 for x in params})
    den = lcm(*(int(x.q) for x in u))
    mod = 1
    while den%(5*mod)==0:
        mod *= 5
    w = [int(den*x)%mod for x in u]
w = sp.Matrix(w)
assert all(x%mod==0 for x in Q*w) and s.dot(w)%mod != 0
print("modulus, nonzero weights, exact target, target residue:",
      mod,sum(x!=0 for x in w),s.dot(w),s.dot(w)%mod)
print("histogram of all 34 transposition sums:",sorted(Counter(map(int,Q*w)).items()))
print("Nonzero weights: (four tetrad bit masks in hex; weight; even coset count)")
for i,x in enumerate(w):
    if x:
        print(" ".join(f"{m:04x}" for m in reps[i]),int(x),int(s[i]))
```
