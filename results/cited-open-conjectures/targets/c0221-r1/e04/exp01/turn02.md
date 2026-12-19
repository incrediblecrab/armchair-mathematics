```python
from functools import lru_cache
from itertools import combinations
import numpy as np
from scipy.sparse import csr_matrix

p, m, n, s = 65537, 65538, 6, 7
r = (0, 17, 283, 4099, 17921, 49157)

@lru_cache(None)
def comps(d, length):
    if length == 1:
        return [(d,)]
    return [(v,) + tail for v in range(d + 1)
            for tail in comps(d-v, length-1)]

def inc(b, j, k):
    return b[:j] + (b[j]+k,) + b[j+1:]

source = comps(s,n)
col = {a:i for i,a in enumerate(source)}
rows = [(k,b) for k in range(1,s+1) for b in comps(s-k,n)]
row = {v:i for i,v in enumerate(rows)}
A0 = np.zeros((len(rows),len(source)), dtype=np.int64)
A1 = np.zeros_like(A0)
for t,(k,b) in enumerate(rows):
    for j in range(n):
        u = col[inc(b,j,k)]
        A0[t,u] = 1
        A1[t,u] = r[j] + m*b[j]

# Lift the classical Koszul relations using [U_i,U_j]=mq(j-i)U_(i+j).
pairs = [(i,j,g) for i in range(1,n+1) for j in range(i+1,n+1)
         if i+j <= s for g in comps(s-i-j,n)]
K0 = np.zeros((len(pairs),len(rows)), dtype=np.int64)
K1 = np.zeros_like(K0)
for t,(i,j,g) in enumerate(pairs):
    for v in range(n):
        for slot,order,sign in ((i,j,1),(j,i,-1)):
            u = row[slot,inc(g,v,order)]
            K0[t,u] += sign
            K1[t,u] += sign*(r[v]+m*g[v])
    K1[t,row[i+j,g]] -= m*(j-i)

B0,B1,C0,C1 = map(csr_matrix,(K0,K1,A0,A1))
def nonzero(M):
    M.eliminate_zeros()
    return M.nnz
kos_checks = [nonzero(M) for M in (B0@C0, B0@C1+B1@C0, B1@C1)]
print("Koszul relations, nonzero product coefficients by degree:", len(pairs),kos_checks)
assert kos_checks == [0,0,0]

# The extra relation is a weighted characteristic-polynomial identity.
# In slot 7-|I| the coefficient of z_I is
# (-1)^|I| prod_{i in I}(1+qr_i) prod_{i not in I}(1+q(r_i+m)).
N0 = np.zeros(len(rows),dtype=np.int64)
product = [[0]*(n+2) for _ in source]
for size in range(n+1):
    for I in combinations(range(n),size):
        b = tuple(int(j in I) for j in range(n))
        k = s-size
        f = [(-1)**size]
        for j in range(n):
            slope = r[j] if b[j] else r[j]+m
            t = [0]*(len(f)+1)
            for d,x in enumerate(f):
                t[d] += x
                t[d+1] += x*slope
            f = t
        N0[row[k,b]] = f[0]
        for j in range(n):
            out = product[col[inc(b,j,k)]]
            slope = r[j]+m*b[j]
            for d,x in enumerate(f):
                out[d] += x
                out[d+1] += x*slope
newton_checks = [sum(v[d]!=0 for v in product) for d in range(n+2)]
print("Newton relation, nonzero product coefficients by degree:",newton_checks)
assert not any(newton_checks)

def rank_minor(A):
    B = A.copy() % p
    perm = list(range(len(B)))
    h,det = 0,1
    for j in range(B.shape[1]):
        nz = np.flatnonzero(B[h:,j])
        if not len(nz):
            continue
        i = h+int(nz[0])
        if i != h:
            B[[h,i]] = B[[i,h]]
            perm[i],perm[h] = perm[h],perm[i]
        v = int(B[h,j])
        det = det*v % p
        below = h+1+np.flatnonzero(B[h+1:,j])
        if len(below):
            f = B[below,j]*pow(v,-1,p) % p
            B[below,j:] = (B[below,j:]-f[:,None]*B[h,j:]) % p
        h += 1
        if h == len(B):
            break
    ids = perm[:h]
    parity = sum(sum(a>b for b in ids[i+1:]) for i,a in enumerate(ids))%2
    return h, (-det if parity else det)%p

S0 = np.vstack((K0,N0))
for name,A in (("classical full stack",A0),("Koszul at zero",K0),
               ("Koszul plus Newton at zero",S0)):
    print(name,"shape",A.shape,"(rank, sorted pivot minor mod 65537)",rank_minor(A),flush=True)
```
