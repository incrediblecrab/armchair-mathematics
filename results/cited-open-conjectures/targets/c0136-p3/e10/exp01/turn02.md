```python
from itertools import product
from math import comb
import numpy as np

# Test the whole (4,3,3) specialization, not just the 25 samples.
# W = 2^(n-1) 24^g (2g+n-1)! s^2 F has total degree 78 at (23,10).
# Hence 79 distinct residue classes per variable suffice for interpolation.
M, G = 625, 23
i, j = np.triu_indices(79)  # symmetry exchanges the two blocks of size three

def digits(a):
    return tuple((a // 5**r % 5).astype(np.int32) for r in range(3))

Y, Z = digits(i), digits(j)
ones = np.ones(i.size, dtype=np.int32)
O = (ones, 0*ones, 0*ones)

def mul(x, y):
    a, b, c = x
    d, e, f = y
    u, v = b*f + c*e, c*f
    return (a*d-u, a*e+b*d-u-v, a*f+b*e+c*d-v)

def red(x):
    return tuple((a % M).astype(np.int32, copy=False) for a in x)

def val(a):
    return next((e for e in range(4) if a % 5**(e+1)), 4)

vtab = np.array([val(a) for a in range(M)], dtype=np.int8)
states = sorted((t for t in product(range(5), range(4), range(4)) if any(t)), key=sum)
T, V = {}, {}
for state in states:
    a, b, c = state
    n = sum(state)
    s = tuple(a*o+b*y+c*z for o,y,z in zip(O,Y,Z))
    s3 = red(mul(s, red(mul(s,s))))
    pieces = []
    for A in product(*(range(d+1) for d in state)):
        B = tuple(x-y for x,y in zip(state,A))
        if not any(A) or not any(B) or A > B:
            continue
        w = comb(a,A[0])*comb(b,A[1])*comb(c,A[2])*(1 if A == B else 2)
        pieces.append((T[A],T[B],V[A],V[B],sum(A),w))
    row, vals = [], []
    for g in range(G+1):
        m = 2*g+n-1
        if m == 0:
            r = O
        else:
            acc = [np.zeros(i.size, dtype=np.int64) for _ in range(3)]
            for A,B,va,vb,na,w in pieces:
                for h in range(g+1):
                    coeff = w*comb(m-1,2*h+na-1) % M
                    if va[h]+vb[g-h]+int(vtab[coeff]) >= 4:
                        continue
                    term = mul(A[h],B[g-h])
                    for l in range(3):
                        acc[l] += coeff*term[l]
            r = mul(s, red(acc))
            if g:
                r = tuple(x+2*(m-1)*y for x,y in zip(r,mul(s3,row[-1])))
            r = red(r)
        row.append(r)
        vals.append(min(int(vtab[x].min()) for x in r))
    T[state], V[state] = row, vals

W = np.stack(T[(4,3,3)][23])
sample = np.flatnonzero((i == 5) & (j == 25)).item()  # Y=alpha, Z=alpha^2
assert tuple(W[:,sample]) == tuple(a % M for a in (187250,16125,143625))
v = vtab[W].min(axis=0)
print("unordered grid pairs:", i.size, "counts by v5(W), capped at 4:",
      np.bincount(v,minlength=5).tolist())
t = int(np.argmin(v))
print("minimum:", int(v[t]), "Y,Z base-5 indices:", (int(i[t]),int(j[t])),
      "W coordinates mod 625:", W[:,t].tolist())
print("sample W(alpha,alpha^2) mod 625:", W[:,sample].tolist())
```
