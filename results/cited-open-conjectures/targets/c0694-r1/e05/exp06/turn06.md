```python
from collections import Counter
from itertools import permutations, combinations
from functools import reduce
from math import gcd
import numpy as np

# Rebuild the relaxed quotient. Blocks are unordered; bit i labels point i.
basis = np.array([(a,b,c,d) for a,b,c,d in permutations(range(1,16),4)
                  if c != (a^b) and d not in (a^b,a^c,b^c,a^b^c)], dtype=np.uint16)
assert len(basis) == 20160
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
Q = np.array([[r[j] for j in range(d)] for r in rows],dtype=object)
s = np.array([len(o)*24**5//645120 for o in orbs],dtype=object)
assert d == 34 and sum(s)==32432400 and (Q.T@s==120*s).all()
assert all(len(o)*24**5%645120==0 for o in orbs)
print("Rebuilt quotient:",d,"orbits;",sum(s),"odd cosets",flush=True)

# Integer matrix products, no rational rank computations. The candidate
# roots are contents of partitions with <=4 rows; verify annihilation directly.
def parts(n,k,m):
    if not n:
        yield ()
    elif k:
        for i in range(1,min(n,m)+1):
            for t in parts(n-i,k-1,i):
                yield (i,)+t
roots = sorted({sum(a*(a-1)//2-i*a for i,a in enumerate(lam))
                for lam in parts(16,4,16)}-{0})
def apply(roots,v):
    for c in roots:
        v = Q@v-c*v
    return v
P = apply(roots,np.eye(d,dtype=object))
assert not (Q@P).any() and P.any()
i = next(i for i in range(d) if P[i].any())
j = next(j for j in range(d) if any(P[i,a]*P[j,b]!=P[i,b]*P[j,a]
                                     for a,b in combinations(range(d),2)))
pairs = [tuple(map(int,c)) for c in zip(P[i],P[j])]
def det(a,b):
    return a[0]*b[1]-a[1]*b[0]
best = {}
def test(ids,cs):
    if not all(cs): return
    g = reduce(gcd,cs)
    cs = tuple(x//(g if cs[0]>0 else -g) for x in cs)
    target = sum(s[k]*x for k,x in zip(ids,cs))
    if target%120==0: return
    score = (sum(map(abs,cs)),max(map(abs,cs)),ids)
    if len(ids) in best and score>=best[len(ids)][0]: return
    v = np.zeros(d,dtype=object)
    for k,x in zip(ids,cs): v[k]=x
    if not (P@v).any():
        best[len(ids)] = score,cs,v,target

for a in range(d):
    if not any(pairs[a]): test((a,),(1,))
for a,b in combinations(range(d),2):
    A,B = pairs[a],pairs[b]
    if det(A,B)==0 and any(A) and any(B):
        h = 0 if A[0] else 1
        test((a,b),(B[h],-A[h]))
for a,b,c in combinations(range(d),3):
    A,B,C = pairs[a],pairs[b],pairs[c]
    test((a,b,c),(det(B,C),det(C,A),det(A,B)))
from fractions import Fraction
for size,(score,cs,v,target) in sorted(best.items()):
    print("Support",size,"forced statistic",Fraction(target,120))
    for k,x in zip(score[2],cs):
        print(x," ".join(f"{m:04x}" for m in reps[k]),"cosets",s[k])
    necessary = [c for c in roots if apply([h for h in roots if h!=c],v).any()]
    assert not apply(necessary,v).any() and all(necessary)
    print("Verified annihilator roots (no zero):",necessary,flush=True)
```
