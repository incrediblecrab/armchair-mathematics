```python
from itertools import product, combinations, combinations_with_replacement
from collections import Counter
import numpy as np

# Polynomial-basis integers in F2[t]/(t^4+t+1).
E = [1]
for _ in range(14):
    a = E[-1] << 1
    E.append(a ^ (0x13 if a & 16 else 0))
assert len(set(E)) == 15
L = {a: i for i, a in enumerate(E)}
M = np.array([[E[(L[a]+L[b]) % 15] if a and b else 0
               for b in range(16)] for a in range(16)], dtype=np.uint8)
inv = np.array([0] + [E[-L[a] % 15] for a in range(1,16)], dtype=np.uint8)
sq = M.diagonal()
cube = M[sq, np.arange(16)]
zeta = E[3]
seconds = {min(E[(i+3*j) % 15] for j in range(5)) for i in range(3)}

# In each projective orbit normalize the first nonzero coordinate to 1,
# then minimize the second nonzero coordinate under the fifth roots.
counts = np.zeros((15,)*4, dtype=np.int32)
free = []
fixed = []
for k in range(5):
    for tail in product(range(16), repeat=4-k):
        b = next((v for v in tail if v), 0)
        if b and b not in seconds:
            continue
        p = (0,)*k + (1,) + tail
        ix = []
        is_one = True
        for w in range(1,5):
            j = 2*w % 5
            c = cube[p[j]]
            v = 0
            for i in range(5):
                if i != j:
                    v ^= int(M[sq[p[i]], p[(w-2*i) % 5]])
            if c:
                lam = int(M[v, inv[c]])
                if not lam:
                    break
                ix.append(lam-1)
                is_one &= lam == 1
            elif v:
                break
            else:
                ix.append(slice(None))
        else:
            counts[tuple(ix)] += 5 if b else 1
            if is_one:
                (free if b else fixed).append(p)

print("F16-rational point census (point count: parameter count):",
      sorted(Counter(map(int, counts.ravel())).items()))
print("parameters with exactly 81 rational points, first 20:",
      (1+np.argwhere(counts == 81)[:20]).tolist())

# For lambda=(1,1,1,1), Fourier coordinates y_j=sum_i zeta^(ij)x_i
# give precisely y_j^3=y_0^3: the four F_w are the nonconstant
# coefficients of (sum_i x_i T^i)^3 modulo T^5-1. Thus y_0 never
# vanishes, and all 3^4 points are simple, even over the algebraic closure.
assert fixed == [(1,0,0,0,0)] and len(free) == 16
free.sort()
P = np.array(free, dtype=np.uint8)
mons = list(combinations_with_replacement(range(5), 4))
blocks = []
for w in range(5):
    cols = []
    for mon in mons:
        if sum(mon) % 5 == w:
            v = np.ones(16, dtype=np.uint8)
            for i in mon:
                v = M[v, P[:,i]]
            cols.append(v)
    blocks.append(np.stack(cols, axis=1))

def ranks(A):
    A = A.copy()
    n, nr, nc = A.shape
    r = np.zeros(n, dtype=int)
    rows = np.arange(nr)
    for c in range(nc):
        nz = (A[:,:,c] != 0) & (rows[None,:] >= r[:,None])
        ids = np.flatnonzero(nz.any(axis=1))
        if not len(ids):
            continue
        i = r[ids]
        j = nz[ids].argmax(axis=1)
        A[ids,i], A[ids,j] = A[ids,j].copy(), A[ids,i].copy()
        piv = M[inv[A[ids,i,c]][:,None], A[ids,i,:]]
        coeff = A[ids,:,c].copy()
        coeff[rows[None,:] <= i[:,None]] = 0
        A[ids] ^= M[coeff[:,:,None], piv[:,None,:]]
        r[ids] += 1
    return r

choices = np.array(list(combinations(range(16),7)))
R = np.concatenate([
    np.column_stack([ranks(B[sel]) for B in blocks])
    for sel in np.array_split(choices, 24)
])
H = R.sum(axis=1)
omega = sorted((a for a in product(range(4), repeat=5)
                if sum(a)==3 and 3 not in a[1:4]), reverse=True)[9-(4-1)-1]
print("omega, H':", omega, sum(a*3**(3-i) for i,a in enumerate(omega[:4])))
print("lambda=(1,1,1,1); choices:", len(H), "quartic rank histogram:",
      sorted(Counter(map(int,H)).items()))
i = H.argmin()
print("minimum: h, five ranks, complementary cubic kernel dimension:",
      int(H[i]), R[i].tolist(), 4+35-int(H[i]))
print("seven representatives attaining minimum:", P[choices[i]].tolist())
```
