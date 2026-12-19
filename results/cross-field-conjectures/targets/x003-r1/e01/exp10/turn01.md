```python
import itertools as it
import math
from fractions import Fraction as Fr
import numpy as np

C = np.array([[-1,1,4],[4,-1,1],[1,4,-1]], dtype=np.int64)
K = np.stack([np.cross(C[:,(i+1)%3], C[:,(i+2)%3]) for i in range(3)], axis=1)
assert np.array_equal(C.T @ K, 76*np.eye(3, dtype=np.int64))
coeff = [v for v in it.product(range(-3,4), repeat=3)
         if (0,0,0) < v and sum(x*x for x in v) <= 14]
G = np.array([v for v in coeff if v[0]%2 == v[1]%2 == v[2]%2])
F = np.array([v for v in coeff if sum(v)%2 == 0])

def rot(q):
    s,x,y,z = q
    return [[s*s+x*x-y*y-z*z, 2*(x*y-s*z), 2*(x*z+s*y)],
            [2*(x*y+s*z), s*s-x*x+y*y-z*z, 2*(y*z-s*x)],
            [2*(x*z-s*y), 2*(y*z+s*x), s*s-x*x-y*y+z*z]]

qs = []
for s in range(1,13):
    for x,y,z in it.product(range(-5,6), repeat=3):
        q = s,x,y,z
        m = max(abs(x),abs(y),abs(z))
        if (s+m)**2 <= 2*s*s and abs(x)+abs(y)+abs(z)<=s and math.gcd(*q)==1:
            qs.append(q)
qs.sort(key=lambda q: sum(t*t for t in q))
M = np.array([rot(q) for q in qs])
h = np.array([sum(t*t for t in q) for q in qs])
starts = np.r_[0, np.flatnonzero(np.diff(h))+1]
MC = M @ C
MK = M @ K

T = 24
records = {}
tot = eq = above = 0

def save(label, mask, n, d, i, j, p, f):
    vals = np.where(mask, n, -1)
    groupmax = np.maximum.reduceat(vals, starts)
    for k in np.flatnonzero(groupmax >= 0):
        pos = starts[k]
        score = Fr(int(groupmax[k]), int(d[pos]))
        if label not in records or score > records[label][0]:
            r = pos + int(np.flatnonzero(vals[pos:] == groupmax[k])[0])
            records[label] = (score, Fr(i,T), Fr(j,T), qs[r],
                              Fr(int(p[r]), int(h[r])*T),
                              Fr(int(f[r]), int(h[r])*76*i*j))

for i,j in it.product(range(11,T+1), repeat=2):
    p = np.abs((MC * [i,j,T]) @ G.T).sum(axis=1).min(axis=1)
    f = np.abs((MK * [T*j,T*i,i*j]) @ F.T).sum(axis=1).min(axis=1)
    n = p*f
    d = 2*76*T*i*j*h*h
    eq += int(np.count_nonzero(n == 3*d))
    above += int(np.count_nonzero(n > 3*d))
    tot += len(qs)
    save("all", True, n,d,i,j,p,f)
    if i != j and j != T and i != T:
        save("three distinct stretches", True, n,d,i,j,p,f)
    if min(i,j) <= 18:
        save("stretch ratio >= 4/3", True, n,d,i,j,p,f)
    if i == j == T:
        save("rotation only, strictly below 3", n<3*d, n,d,i,j,p,f)

print("C^T C =", (C.T @ C).tolist(), "cofactor =", K.tolist())
print("coefficient pairs G,F:", len(G),len(F), "rotations:", len(qs))
print("parameter tuples, equal, above:", tot,eq,above)
for label, r in records.items():
    print(label, "product,a,b,(s,x,y,z),P,Q:", *(str(v) for v in r))
```
