```python
from functools import lru_cache
import numpy as np

P = 65537
r = (0, 0, 1, 2)

@lru_cache(None)
def comps(n, k=4):
    if n < 0:
        return ()
    if k == 1:
        return ((n,),)
    return tuple((i,) + z for i in range(n + 1) for z in comps(n-i, k-1))

@lru_cache(None)
def basis(K, b):
    return tuple((k, v) for k in comps(K) for v in comps(b)
                 if all(v[j] <= r[j] + 3*k[j] for j in range(4)))

def swap(z):
    return tuple((t[1], t[0], t[2], t[3]) for t in z)

def bump(t, j, d):
    return t[:j] + (t[j]+d,) + t[j+1:]

@lru_cache(None)
def reps(K, b, sign):
    return tuple(z for z in basis(K, b)
                 if z < swap(z) or (sign == 1 and z == swap(z)))

def stack(K, b, sign, q=0, primitive=False):
    domain = reps(K, b, sign)
    index = {}
    for i, z in enumerate(domain):
        index[z] = (i, 1)
        if z != swap(z):
            index[swap(z)] = (i, sign)

    rows = []
    def add(terms):
        row = {}
        for z, c in terms:
            if z in index:
                i, factor = index[z]
                row[i] = row.get(i, 0) + factor*c
        rows.append(row)

    for s in range(1, min(K, 4)+1):
        for h in range(min(3*s, b)+1):
            for a, u in reps(K-s, b-h, sign):
                add(((bump(a,j,s), bump(u,j,h)), 1+q*(r[j]+3*a[j]))
                    for j in range(4))
    if primitive:
        for k, u in reps(K, b-1, sign):
            add(((k, bump(u,j,1)), r[j]+3*k[j]-u[j])
                for j in range(4) if u[j] < r[j]+3*k[j])

    A = np.zeros((len(rows), len(domain)), dtype=np.int64)
    for i, row in enumerate(rows):
        for j, c in row.items():
            A[i,j] = c
    return A

def rank_minor(A):
    A = A % P
    m, n = A.shape
    labels = list(range(m))
    I, J, det = [], [], 1
    for j in range(n):
        k = len(I)
        nz = np.flatnonzero(A[k:, j])
        if not len(nz):
            continue
        i = k + int(nz[0])
        if i != k:
            A[[i,k]] = A[[k,i]]
            labels[i], labels[k] = labels[k], labels[i]
        pivot = int(A[k,j])
        det = det * pivot % P
        I.append(labels[k])
        J.append(j)
        inv = pow(pivot, -1, P)
        affected = k+1 + np.flatnonzero(A[k+1:,j])
        for start in range(0, len(affected), 96):
            ix = affected[start:start+96]
            c = (A[ix,j] * inv % P)[:,None]
            A[ix,j:] = (A[ix,j:] - c*A[k,j:]) % P
    return I, J, det

for K, b, bounds in [(4,7,(3,7)), (5,9,(1,3))]:
    N = sum(r) + 3*K
    for sign, lower in zip((1,-1), bounds):
        A = stack(K, b, sign)
        I, J, det = rank_minor(A)
        upper = A.shape[1] - len(J)
        assert upper >= lower
        print("weight", (N-b,b), "sign", sign, "shape", A.shape,
              "rank_mod", len(J), "pivot_minor_mod", det,
              "middle_upper", upper, "inherited_lower", lower, flush=True)
        if upper > lower:
            for t in range(5,b+1):
                H = stack(K,t,sign,primitive=True)
                _, cols, d = rank_minor(H)
                print("  primitive", (N-t,t), "shape", H.shape,
                      "nullity_upper", H.shape[1]-len(cols),
                      "pivot_minor_mod", d, flush=True)
```
