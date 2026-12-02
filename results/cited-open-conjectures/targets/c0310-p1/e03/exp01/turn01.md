```python
from math import factorial, prod
from hashlib import sha256
import numpy as np
from sympy import isprime

def entry(n):
    c = [1]
    for h in range(1, n + 1):
        a = n + 1 - h
        c = [a*x + h*y for x, y in zip(c + [0], [0] + c)]
    return c

def ntt(a, roots, rev, p):
    b = a[:, rev].copy(order="C")
    N = len(rev)
    h = 1
    while h < N:
        z = b.reshape(len(b), -1, 2*h)
        u = z[:, :, :h].copy()
        v = (z[:, :, h:] * roots[:N//2:N//(2*h)]) % p
        z[:, :, :h] = (u + v) % p
        z[:, :, h:] = (u - v) % p
        h *= 2
    return b

def inverses(v, p):
    levels = []
    while len(v) > 1:
        levels.append(v)
        v = (v[::2] * v[1::2]) % p
    u = np.array([pow(int(v[0]), -1, p)], dtype=np.int64)
    for v in reversed(levels):
        w = np.empty_like(v)
        w[::2] = (u * v[1::2]) % p
        w[1::2] = (u * v[::2]) % p
        u = w
    return u

def grid_dets(values, r, p):
    A = values[np.add.outer(np.arange(r), np.arange(r))]
    d = np.ones(values.shape[1], dtype=np.int64)
    for j in range(r):
        for t in np.flatnonzero(A[j, j] == 0):
            for i in range(j+1, r):
                if A[i, j, t]:
                    A[[j,i], :, t] = A[[i,j], :, t]
                    d[t] = -d[t]
                    break
            else:
                d[t] = 0
                A[j, j, t] = 1
        piv = A[j, j]
        d = (d * piv) % p
        if j+1 < r:
            m = (A[j+1:, j] * inverses(piv, p)) % p
            block = A[j+1:, j+1:]
            block[:] = (block - m[:, None, :] * A[j, j+1:]) % p
    return d

def integer_det_at(r, s, q):
    f = [prod(n+1-h+h*q for h in range(1,n+1))
         for n in range(s, s+2*r-1)]
    A = [f[i:i+r] for i in range(r)]
    prev, sign = 1, 1
    for j in range(r-1):
        if not A[j][j]:
            i = next((i for i in range(j+1,r) if A[i][j]), None)
            if i is None:
                return 0
            A[j], A[i] = A[i], A[j]
            sign = -sign
        piv = A[j][j]
        for i in range(j+1,r):
            for k in range(j+1,r):
                v = A[i][k]*piv - A[i][j]*A[j][k]
                A[i][k], rem = divmod(v, prev)
                assert rem == 0
        prev = piv
    return sign*A[-1][-1]

def test(r, s):
    D = r*(s+r-1)
    N = 1 << D.bit_length()
    rev = np.array([int(f"{i:0{N.bit_length()-1}b}"[::-1], 2) for i in range(N)])
    polys = [entry(n) for n in range(s, s+2*r-1)]
    bound = factorial(r)*(s+2*r-1)**D
    c, M, count = [0]*(D+1), 1, 0
    p = (1 << 31) + 1
    while M <= 2*bound:
        p -= N
        while not isprime(p):
            p -= N
        assert p > 2 and (p-1) % N == 0
        g = 2
        while True:
            w = pow(g, (p-1)//N, p)
            if pow(w, N//2, p) == p-1:
                break
            g += 1
        roots = [1]
        for _ in range(N-1):
            roots.append(roots[-1]*w % p)
        roots = np.array(roots, dtype=np.int64)
        a = np.zeros((2*r-1, N), dtype=np.int64)
        for i, f in enumerate(polys):
            a[i, :len(f)] = [x % p for x in f]
        v = grid_dets(ntt(a, roots, rev, p), r, p)
        z = ntt(v[None, :], np.roll(roots[::-1], 1), rev, p)[0]
        z = (z * pow(N, -1, p)) % p
        assert not np.any(z[D+1:])
        inv = pow(M, -1, p)
        c = [x + M*(((int(y)-x)*inv) % p) for x,y in zip(c,z)]
        M *= p
        count += 1

    c = [x if 2*x < M else x-M for x in c]
    assert max(map(abs,c)) <= bound
    assert c == c[::-1]
    assert c[0] == prod(factorial(j)*factorial(s+j) for j in range(r))
    assert sum(c) == integer_det_at(r,s,1)
    assert sum(x << k for k,x in enumerate(c)) == integer_det_at(r,s,2)
    mid = D//2
    neg = [k for k,x in enumerate(c) if x < 0]
    print("r s D N primes CRT_bits:", r,s,D,N,count,M.bit_length())
    print("positive zero negative:", sum(x>0 for x in c), c.count(0), len(neg))
    print("strict rises to midpoint:", sum(c[k]>c[k-1] for k in range(1,mid+1)), "/", mid)
    print("minimum k in [7,mid]:", min(range(7,mid+1),key=c.__getitem__))
    print("midpoint digits and residue mod 1000000007:", len(str(c[mid])), c[mid] % 1000000007)
    print("sha256 of comma-separated decimal coefficients:",
          sha256(",".join(map(str,c)).encode("ascii")).hexdigest(), flush=True)
    if neg:
        print("first negative k and exact coefficient:",neg[0],c[neg[0]],flush=True)

for shape in [(13,48), (15,64)]:
    test(*shape)
```
