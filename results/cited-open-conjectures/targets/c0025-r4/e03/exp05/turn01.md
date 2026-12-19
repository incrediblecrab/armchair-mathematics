```python
from collections import deque
from fractions import Fraction
from functools import lru_cache
from itertools import product
from math import gcd, lcm, prod, isqrt

import numpy as np
import sympy as sp
from sympy.matrices.normalforms import smith_normal_form

I = np.eye(6, dtype=np.int64)
A = 2*I
for i, j in [(0,2), (2,3), (3,4), (4,5), (1,3)]:
    A[i,j] = A[j,i] = -1
S = [I - np.outer(A[:,i], I[i]) for i in range(6)]

def vector_orbit(v, generators):
    seen = {tuple(v)}
    queue = [v]
    for x in queue:
        for s in generators:
            y = s @ x
            if tuple(y) not in seen:
                seen.add(tuple(y))
                queue.append(y)
    return np.array(sorted(seen))

weights = vector_orbit(I[0], S)
roots = vector_orbit(I[0], [s.T for s in S])
roots = roots[(roots >= 0).all(axis=1)]
Y = roots @ A
assert len(weights) == 27 and len(roots) == 36
wi = {tuple(x): i for i,x in enumerate(weights)}
ri = {tuple(sign*x): i for i,x in enumerate(Y) for sign in (1,-1)}
def perm(w, X, index):
    return tuple(index[tuple(x)] for x in X @ w.T)
ref = [I - np.outer(y, a) for y,a in zip(Y, roots)]
rr = [perm(s, Y, ri) for s in ref]
rw = [perm(s, weights, wi) for s in ref]
sr = [perm(s, Y, ri) for s in S]

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

def move(m, p):
    return sum(1 << p[i] for i in bits(m))

def close(seed):
    gens = list(bits(seed))
    queue = gens.copy()
    m = seed
    for i in queue:
        for j in gens:
            k = rr[j][i]
            if not (m >> k) & 1:
                queue.append(k)
                m |= 1 << k
    return m

positive = {tuple(a): i for i,a in enumerate(roots)}
decomp = [[] for _ in roots]
for i,a in enumerate(roots):
    for j in range(i):
        k = positive.get(tuple(a + roots[j]))
        if k is not None:
            decomp[k].append((1 << i) | (1 << j))

def simple(m):
    return [i for i in bits(m) if not any((m & b) == b for b in decomp[i])]

# Return an ambient Smith basis and its inverse, keeping the integral root span.
def smith_basis(m):
    B = Y[simple(m)].T.astype(object)
    r = B.shape[1]
    U, V = I.astype(object), I.astype(object)
    def swap(i,j):
        if i != j:
            B[[i,j]] = B[[j,i]]
            U[[i,j]] = U[[j,i]]
            V[:,[i,j]] = V[:,[j,i]]
    def add(i,j,h):
        if h:
            B[i] += h*B[j]
            U[i] += h*U[j]
            V[:,j] -= h*V[:,i]
    for k in range(r):
        _,i,j = min((abs(B[i,j]),i,j) for i in range(k,6)
                    for j in range(k,r) if B[i,j])
        swap(i,k)
        B[:,[k,j]] = B[:,[j,k]]
        while True:
            for i in range(k+1,6):
                add(i,k,-(B[i,k] // B[k,k]))
                if B[i,k]:
                    swap(i,k)
                    break
            else:
                for j in range(k+1,r):
                    B[:,j] -= (B[k,j] // B[k,k])*B[:,k]
                    if B[k,j]:
                        B[:,[j,k]] = B[:,[k,j]]
                        break
                else:
                    bad = next((i for i in range(k+1,6) for j in range(k+1,r)
                                if B[i,j] % B[k,k]), None)
                    if bad is None:
                        break
                    add(k,bad,1)
    ds = tuple(abs(int(B[i,i])) for i in range(r))
    if r:
        sn = smith_normal_form(sp.Matrix(Y[simple(m)].T.tolist()), domain=sp.ZZ)
        assert ds == tuple(abs(int(sn[i,i])) for i in range(r))
        B0 = U @ Y[simple(m)].T
        assert not B0[r:].any() and all(not (B0[i] % d).any() for i,d in enumerate(ds))
    assert np.array_equal(U @ V, I)
    return ds, U.astype(np.int64), V.astype(np.int64)

# Generate every reflection subsystem, extending only one representative
# per Weyl orbit. Transport the Smith basis along each conjugation.
info = {}
representatives = []
def install(m):
    if m in info:
        return
    representatives.append(m)
    info[m] = smith_basis(m)
    queue = [m]
    for n in queue:
        ds,U,V = info[n]
        for s,p in zip(S,sr):
            t = move(n,p)
            if t not in info:
                info[t] = ds,U@s,s@V
                queue.append(t)
install(0)
for m in representatives:
    for i in range(36):
        if not (m >> i) & 1:
            install(close(m | (1 << i)))
print("root subsystems, conjugacy types:", len(info), len(representatives), flush=True)

def weyl_classes():
    words = {I.tobytes(): ""}
    queue = [I]
    for x in queue:
        word = words[x.tobytes()]
        for i,s in enumerate(S,1):
            z = s@x
            key = z.tobytes()
            if key not in words:
                words[key] = str(i)+word
                queue.append(z)
    assert len(queue) == 51840
    todo = set(words)
    answer = []
    for x in queue:
        key = x.tobytes()
        if key not in todo:
            continue
        todo.remove(key)
        conj = [x]
        for y in conj:
            for s in S:
                z = s@y@s
                k = z.tobytes()
                if k in todo:
                    todo.remove(k)
                    conj.append(z)
        answer.append((words[key] or "id",x,len(conj)))
    assert not todo and len(answer) == 25
    return answer

classes = weyl_classes()
qs = sorted({p**a for p in range(2,181) if sp.isprime(p)
             for a in range(1,8) if p**a < 181})
Q = np.array(qs, dtype=np.int64)

@lru_cache(None)
def charpoly(entries):
    if not entries:
        return (1,)
    n = isqrt(len(entries))
    return tuple(map(int, sp.Matrix(n,n,entries).charpoly().all_coeffs()))

@lru_cache(None)
def torsion_kernels(ds, entries):
    if not ds:
        return (1,)
    n = len(ds)
    period = lcm(*ds)
    ans = [0]*period
    for t in product(*(range(d) for d in ds)):
        image = [sum(entries[n*i+j]*t[j] for j in range(n)) for i in range(n)]
        for q in range(period):
            ans[q] += all((q*x-y) % d == 0 for x,y,d in zip(t,image,ds))
    return tuple(ans)

@lru_cache(None)
def order_vector(poly, torsion):
    return np.polyval(poly,Q) * np.array([torsion[q % len(torsion)] for q in qs])

def index_vector(w,m):
    ds,U,V = info[m]
    r = len(ds)
    M = U@w@V
    assert not M[r:,:r].any()
    idx = [i for i,d in enumerate(ds) if d > 1]
    T = torsion_kernels(tuple(ds[i] for i in idx), tuple(int(M[i,j]) for i in idx for j in idx))
    return order_vector(charpoly(tuple(map(int,M[r:,r:].flat))), T)

@lru_cache(None)
def labels(m):
    parent = list(range(27))
    def find(i):
        while parent[i] != i:
            i = parent[i]
        return i
    for j in simple(m):
        for i,k in enumerate(rw[j]):
            parent[find(i)] = find(k)
    return tuple(find(i) for i in range(27))

delta = [Fraction() for _ in qs]
semicheck = [0]*len(qs)
weyl_der = 0
certs = []
allm = sorted(info, key=int.bit_count, reverse=True)
for word,w,size in classes:
    p, pr = perm(w,weights,wi), perm(w,Y,ri)
    nofixed = all(i != k for i,k in enumerate(p))
    weyl_der += size*nofixed
    masks = [m for m in allm if move(m,pr) == m]
    containing = [0]*36
    vals = []
    kept = []
    total = np.zeros(len(Q),dtype=np.int64)
    num = total.copy()
    for j,m in enumerate(masks):
        v = index_vector(w,m).copy()
        if j in (0,len(masks)//2,len(masks)-1):
            for q in (2,4):
                B = np.column_stack((q*I-w,Y[simple(m)].T))
                sn = smith_normal_form(sp.Matrix(B.tolist()),domain=sp.ZZ)
                assert v[qs.index(q)] == abs(prod(int(sn[i,i]) for i in range(6)))
        above = (1 << j)-1
        bj = 1 << j
        for i in bits(m):
            above &= containing[i]
            containing[i] |= bj
        for h in bits(above):
            v -= vals[h]
        assert (v >= 0).all(), (word,m)
        vals.append(v)
        total += v
        if nofixed:
            L = labels(m)
            if all(L[i] != L[k] for i,k in enumerate(p)):
                num += v
                kept.append((m,v))
    den = index_vector(w,0)
    assert np.array_equal(total,den)
    centralizer = 51840//size
    for j,q in enumerate(qs):
        delta[j] += Fraction(int(num[j]),centralizer*int(den[j]))
        semicheck[j] += size*int(den[j])
    certs.append((word,centralizer,den,kept))
    if nofixed:
        print("q=2 word,Cw,retained,torus,stable strata:", word,centralizer,
              int(num[0]),int(den[0]),len(masks),flush=True)

assert weyl_der == 23744
assert semicheck == [51840*q**6 for q in qs]
target = Fraction(89,325)
for j,(q,d) in enumerate(zip(qs,delta)):
    G = q**36*prod(q**e-1 for e in (2,5,6,8,9,12))//gcd(3,q-1)
    D = d*G
    assert D.denominator == 1
    if q <= 9 or d <= target or q == qs[-1]:
        degree = (q**9-1)*(q**12-1)//((q-1)*(q**4-1))
        print("q,degree,delta,D,325D-89G:", q,degree,d,D,325*D-89*G)
    if d < target:
        for word,c,den,kept in certs:
            rows = [(hex(m),int(v[j])) for m,v in kept if v[j]]
            if rows:
                print("certificate word,Cw,torus,(root mask,count):",word,c,int(den[j]),rows)
print("tested:",qs)
print("minimum (delta,q):",min(zip(delta,qs)), "minimum excess:",min(delta)-target)
print("decreases at:",[qs[i] for i in range(1,len(qs)) if delta[i]<delta[i-1]])
print("strict violations:",sum(d<target for d in delta))
```
