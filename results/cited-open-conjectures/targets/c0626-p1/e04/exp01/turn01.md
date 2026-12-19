```python
from itertools import product, combinations_with_replacement
from collections import Counter
import numpy as np

# Five independent opposite pairs, then four unrestricted projected points.
# Normalize the first point outside the five-space to e6. Signed permutations
# of the five axes act on rows of the remaining three points.
F = lambda d: np.array(list(product(range(3), repeat=d)), dtype=np.int16)
Z = F(3)
dirs = Z[[next((v for v in z if v), 0) == 1 for z in Z]]
rows = np.vstack((np.zeros((1, 3), dtype=np.int16), dirs))
profiles = np.array(list(combinations_with_replacement(range(len(rows)), 5)))
s = ((rows @ dirs.T) % 3 != 0)[profiles].sum(axis=1)

# Any projected relation with five +1 and five -1 is fatal: it is
# a seven-subset collision (pad both sides), and its residues sum to 15.
def pair_counts(k):
    states = {(0, 0)}
    for i in range(5):
        choices = ((1, 0), (0, 1), (1, 1)) if i < k else ((0, 0), (2, 0), (0, 2))
        states = {(a+c, b+d) for a,b in states for c,d in choices}
    return states

forbid = np.array([[[(5-a, 5-b) in pair_counts(k) for b in range(5)]
                    for a in range(5)] for k in range(6)])
eye = np.eye(6, dtype=np.int16)
prefix = np.vstack((eye[:5], -eye[:5], eye[5:])) % 3

def kernel(M):
    M = M.copy() % 3
    r, piv = 0, []
    for j in range(M.shape[1]):
        p = np.flatnonzero(M[r:, j])
        if not len(p):
            continue
        i = r + int(p[0])
        M[[r,i]] = M[[i,r]]
        M[r] = M[r] * M[r,j] % 3
        v = M[:,j].copy()
        v[r] = 0
        M = (M - v[:,None]*M[r]) % 3
        piv.append(j)
        r += 1
    free = sorted(set(range(M.shape[1])) - set(piv))
    B = np.zeros((len(free), M.shape[1]), dtype=np.int16)
    B[:,free] = np.eye(len(free), dtype=np.int16)
    B[:,piv] = -M[:r,free].T % 3
    return B, free

def certify(U):
    h = U.sum(axis=0) % 3
    t = np.eye(7, dtype=np.int16)[6]
    w = (-h-t) % 3
    dp = np.zeros((16,) + (3,)*7, dtype=np.int64)
    dp[(0,)*8] = 1
    for g in np.vstack((U,U,w)):
        dp[1:] += np.roll(dp[:-1], tuple(map(int,g)), axis=tuple(range(1,8)))
    return w.tolist(), int(dp[(15,)+(0,)*7])

dims, classes = Counter(), Counter()
def test(P, label):
    B, free = kernel(np.vstack((P.T, np.ones(14,dtype=np.int16))))
    Zc = F(len(B))
    words = Zc @ B % 3
    n1, n2 = (words==1).sum(axis=1), (words==2).sum(axis=1)
    Q, _ = kernel(Zc[n1==n2])
    dims[label,len(Q)] += 1
    obstruct = Zc[n1+2*n2==15]
    for g in F(len(Q)) @ Q % 3:
        if np.any((obstruct @ g) % 3 == 0):
            continue
        x = np.zeros(14, dtype=np.int16)
        x[free] = g
        U = np.column_stack((P,x))
        w,N = certify(U)
        print("HIT",label,"U =",U.tolist(),"w =",w,"indexed N15 =",N,flush=True)
        assert N == 0
        raise SystemExit

for beta in Z:
    c = (-dirs @ beta) % 3
    a = (dirs==1).sum(axis=1) + (c==1)
    b = (dirs==2).sum(axis=1) + (c==2)
    alive = ~forbid[s,a,b].any(axis=1)
    classes["five-pair profiles"] += len(alive)
    classes["eliminated by (5,5)"] += int((~alive).sum())
    for i in np.flatnonzero(alive):
        tail = np.vstack((rows[profiles[i]], beta)).T
        test(np.vstack((prefix,tail)), "five-pair survivors")

rng = np.random.default_rng(20261203)
basis = np.vstack((np.zeros((1,6),dtype=np.int16), eye))
for _ in range(256):
    test(np.vstack((basis,rng.integers(0,3,size=(7,6),dtype=np.int16))), "unrestricted sample")

print("structured counts:", dict(classes))
print("tag-nullspace dimensions AFTER quotient by affine tags:", dict(dims))
print("No hit.")
```
