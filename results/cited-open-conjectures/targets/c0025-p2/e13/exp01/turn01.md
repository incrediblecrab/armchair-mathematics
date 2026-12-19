```python
import numpy as np
from collections import Counter
from fractions import Fraction
from math import gcd

def experiment(e, q):
    Q = q if e == 1 else q*q
    p = 2 if Q in (2, 4) else q
    a = np.arange(Q)
    x, y = a[:, None], a[None, :]
    if Q == p:
        add, mul = (x+y) % p, (x*y) % p
    else:
        # z^2 = z+1 over F2, -1 over F3, and 2 over F5
        c, h = {2: (1, 1), 3: (2, 0), 5: (2, 0)}[p]
        i, j, k, l = x % p, x//p, y % p, y//p
        add = (i+k) % p + p*((j+l) % p)
        mul = (i*k+c*j*l) % p + p*((i*l+j*k+h*j*l) % p)
    add, mul = add.astype('u1'), mul.astype('u1')
    neg = (add == 0).argmax(axis=1)
    inv = (mul == 1).argmax(axis=1)
    def power(x, n):
        b = 1
        for _ in range(n):
            b = mul[b, x]
        return b
    def mm(A, B):
        P = [mul[A[..., :, j, None], B[..., None, j, :]] for j in range(3)]
        return add[add[P[0], P[1]], P[2]]
    def adj(A):
        B = np.empty_like(A)
        for i in range(3):
            for j in range(3):
                u, v, s, t = (j+1)%3, (j+2)%3, (i+1)%3, (i+2)%3
                B[...,i,j] = add[mul[A[...,u,s],A[...,v,t]],
                                  neg[mul[A[...,u,t],A[...,v,s]]]]
        return B
    weights = Q**np.arange(9, dtype='int64')
    def key(A):
        V = A.reshape(-1, 9)
        z = V[np.arange(len(V)), (V != 0).argmax(axis=1)]
        assert np.all(z)
        return mul[V, inv[z, None]] @ weights
    def decode(K):
        return ((K[:,None]//weights)%Q).astype('u1').reshape(-1,3,3)
    I = np.eye(3,dtype='u1')
    if e == 1:
        V = decode(np.arange(Q**9))
        d = mm(V, adj(V))[:,0,0]
        keys = np.unique(key(V[d == 1]))
    else:
        U, T = [], []
        for b in a:
            for c in a:
                if add[add[c,power(c,q)], mul[b,power(b,q)]] == 0:
                    m = I.copy()
                    m[0,1], m[1,2], m[0,2] = neg[power(b,q)], b, c
                    U.append(m)
        U = np.array(U)
        for c in a[1:]:
            T.append(np.diag([c,power(c,q-1),inv[power(c,q)]]))
        T = decode(np.unique(key(np.array(T))))
        B = mm(T[:,None],U).reshape(-1,3,3)
        w = I[::-1].copy()
        w[1,1] = neg[1]
        Bw = mm(B,w)
        keys = np.unique(np.concatenate([key(B)] + [key(mm(Bw,u)) for u in U]))
    n = len(keys)
    assert n == q**3*(q**3-e)*(q*q-1)//gcd(3,q-e)
    G = decode(keys)
    Gi = adj(G)
    def ids(A):
        k = key(A)
        z = np.searchsorted(keys,k)
        assert np.all(keys[z] == k)
        return z
    one = ids(I)[0]
    def conj(v):
        return ids(mm(mm(Gi,G[v]),G))
    def powers(v):
        L, b = [one], v
        while b != one:
            L.append(b)
            b = ids(mm(G[b],G[v]))[0]
        return L
    cl = np.full(n,-1)
    orders, central, reps = [], [], []
    while np.any(cl < 0):
        v = np.flatnonzero(cl < 0)[0]
        C = np.unique(conj(v))
        assert np.all(cl[C] < 0) and n % len(C) == 0
        cl[C] = len(orders)
        orders.append(len(powers(v)))
        central.append(n//len(C))
        reps.append(v)
    assert sum(n//c for c in central) == n
    R = reps[orders.index(7)]
    S = powers(R)
    N = np.flatnonzero(np.isin(conj(R),S))
    assert len(N) == 21
    def summary(K):
        hit = set(cl[K])
        omitted = tuple(sorted((orders[i],c) for i,c in enumerate(central) if i not in hit))
        D = sum(n//c for _,c in omitted)
        return len(K), omitted, str(Fraction(D,n)), D
    print(('PSL' if e==1 else 'PSU',q), '|G|',n,'classes',len(reps),
          'Singer normalizer',summary(N),flush=True)
    rr = ids(mm(G,G[R]))
    invol = set(np.flatnonzero(np.array(orders)[cl] == 2).tolist())
    rows = Counter()
    while invol:
        v = min(invol)
        orb = set(ids(mm(mm(Gi[N],G[v]),G[N])).tolist())
        assert orb <= invol
        invol -= orb
        yy = ids(mm(G,G[v]))
        seen = np.zeros(n,dtype=bool)
        front = np.array([one])
        seen[front] = True
        size = 1
        while len(front) and size <= 2520:
            nxt = np.unique(np.r_[rr[front],yy[front]])
            front = nxt[~seen[nxt]]
            seen[front] = True
            size += len(front)
        if size <= 2520 and size < n:
            rows[summary(np.flatnonzero(seen))] += len(orb)
    for result,m in sorted(rows.items()):
        print('  <fixed seven,involution>:',result,'involutions:',m,flush=True)

for e,q in [(1,2),(1,4),(-1,3),(-1,5)]:
    experiment(e,q)
```
