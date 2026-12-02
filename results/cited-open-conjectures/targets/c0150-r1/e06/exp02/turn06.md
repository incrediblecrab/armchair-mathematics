```python
from collections import defaultdict
from functools import cache
from itertools import combinations, combinations_with_replacement
from math import comb
import numpy as np

# Same determinant, now allowing both limbs to be rerooted in every possible
# way, with each limb of order <= 6. Keep the two unrooted limb shapes fixed.
p, N = 998244353, 15
kids, size = [()], [1]
lo, hi, blocks = {1: 0}, {1: 1}, {}
for n in range(2, N + 1):
    lo[n] = len(kids)
    blocks[n] = []
    for s in range(1, n):
        tail, limb = [], []
        for t in range(lo[n-s], hi[n-s]):
            lower = max(lo[s], kids[t][-1] if kids[t] else 0)
            for u in range(lower, hi[s]):
                kids.append(kids[t] + (u,))
                size.append(n)
                tail.append(t - lo[n-s])
                limb.append(u - lo[s])
        if tail:
            blocks[n].append((s, np.array(tail), np.array(limb)))
    hi[n] = len(kids)
idx = {c:t for t,c in enumerate(kids)}
H = len(kids)
assert H == len(idx) == 141083

@cache
def free(t):
    if not kids[t] or 2*size[kids[t][-1]] < size[t]:
        return t
    u = kids[t][-1]
    moved = idx[tuple(sorted(kids[u] + (idx[kids[t][:-1]],)))]
    return min(t,moved) if 2*size[u] == size[t] else free(moved)

@cache
def code(t):
    return '(' + ''.join(sorted(code(u) for u in kids[t])) + ')'

def mm(A, B):
    v = np.zeros((len(A), B.shape[1]), dtype=np.int64)
    for k in range(0, A.shape[1], 8):
        v = (v + (A[:,k:k+8] @ B[k:k+8]) % p) % p
    return v

def data(q):
    w = np.array([0] + [pow(1-pow(q,j,p), -1, p) for j in range(1,55)],
                 dtype=np.int64)
    B = {1: np.array([[0,1]], dtype=np.int64)}
    S = {1: w[1:2]}
    for n in range(2, N+1):
        parts = []
        for s,t,u in blocks[n]:
            left = B[n-s][t]
            f = (-B[s][u]) % p
            f[:,0] = S[s][u]
            v = np.zeros((len(t), n+1), dtype=np.int64)
            for j in range(s+1):
                v[:,j:j+n-s+1] += left * f[:,j,None]
            parts.append(v % p)
        B[n] = np.concatenate(parts)
        S[n] = mm(B[n], w[:n+1,None]).ravel()
    F = {}
    for u in range(hi[6]):
        n = size[u]
        j = u-lo[n]
        F[u] = [int(S[n][j])] + [-int(x) for x in B[n][j,1:]]
    return B, F, w

def columns(bundles, data):
    B,F,w = data
    proj = np.zeros((N+1,len(bundles)),dtype=np.int64)
    for j,(u,v) in enumerate(bundles):
        f = [0]*(size[u]+size[v]+1)
        for k,x in enumerate(F[u]):
            for l,y in enumerate(F[v]):
                f[k+l] += x*y
        f = [x % p for x in f]
        for k in range(1,N+1):
            proj[k,j] = sum(x*int(w[k+l]) for l,x in enumerate(f)) % p
    M = np.empty((len(bundles), H),dtype=np.int64)
    for n in range(1,N+1):
        M[:,lo[n]:hi[n]] = mm(B[n], proj[:n+1]).T
    return M

def invrow(y):
    length = 1 << (len(y)-1).bit_length()
    v = np.ones(length,dtype=np.int64)
    v[:len(y)] = np.where(y,y,1)
    levels = []
    while len(v) > 1:
        levels.append(v)
        v = v[0::2]*v[1::2] % p
    a = np.array([pow(int(v[0]),-1,p)],dtype=np.int64)
    for v in reversed(levels):
        u = np.empty_like(v)
        u[0::2] = a*v[1::2] % p
        u[1::2] = a*v[0::2] % p
        a = u
    return a[:len(y)]

def ties(x,y,inv):
    key = x*inv % p
    key[y == 0] = p
    zero = (x == 0) & (y == 0)
    key[zero] = p+1
    ix = np.argsort(key,kind="stable")
    v = key[ix]
    for k0 in np.flatnonzero((v[:-1] == v[1:]) & (v[:-1] != p+1)):
        k = int(k0)
        l = k+1
        while l < len(v) and v[l] == v[k]:
            yield int(ix[k]),int(ix[l])
            l += 1
    for k0 in np.flatnonzero(zero):
        k = int(k0)
        for l in range(len(x)):
            if l != k and (not zero[l] or k < l):
                yield k,l

def det(M,i,j,k,l):
    return (int(M[i,k])*int(M[j,l])-int(M[j,k])*int(M[i,l])) % p

species = defaultdict(list)
for u in range(hi[6]):
    species[free(u)].append(u)
assert [sum(size[t] == k for t in species) for k in range(1,7)] == [1,1,1,2,3,6]
movable = sorted(u for group in species.values() if len(group) > 1 for u in group)
inventory = defaultdict(list)
for u,v in combinations_with_replacement(movable,2):
    inventory[tuple(sorted((free(u),free(v))))].append((u,v))

end3,mid3 = idx[(idx[(0,)],)],idx[(0,0)]
original = {tuple(sorted((end3,idx[(0,0,0)]))),tuple(sorted((mid3,idx[(mid3,)])))}
data_at = [data(q) for q in (3,243)]
stats = defaultdict(lambda: [0,0,0,1])
original_checked = False
survivors = []
for inv,g in sorted(inventory.items()):
    M,R = (columns(g,d) for d in data_at)
    mass = sum(map(size.__getitem__,inv))
    st = stats[mass]
    for j in range(1,len(g)):
        js = set(g[j])
        ii = [i for i in range(j) if js.isdisjoint(g[i])]
        if not ii:
            continue
        inverse = invrow(M[j])
        for i in ii:
            nt,nb,prod = 0,0,1
            for k,l in ties(M[i],M[j],inverse):
                assert det(M,i,j,k,l) == 0
                d = det(R,i,j,k,l)
                nt += 1
                prod = prod*d*d % p
                if d == 0:
                    nb += 1
                    if len(survivors) < 20:
                        survivors.append((code(k),code(l),tuple(map(code,g[i])),tuple(map(code,g[j]))))
            if {g[i],g[j]} == original:
                assert (nt,nb,prod) == (12,0,741550058)
                original_checked = True
            st[0] += 1
            st[1] += nt
            st[2] += nb
            st[3] = st[3]*prod % p
assert original_checked
print("mass, distinct bundle pairs, context-pair comparisons, ties at 3, ties at both, squared determinant product at 243 on ties at 3")
total = [0,0,0,0,1]
for m,(b,t,u,d) in sorted(stats.items()):
    n = b*comb(H,2)
    print(m,b,n,t,u,d)
    for i,x in enumerate((b,n,t,u)):
        total[i] += x
    total[4] = total[4]*d % p
print("TOTAL",total)
print("surviving (C,E,P,Q) codes:",survivors)
```
