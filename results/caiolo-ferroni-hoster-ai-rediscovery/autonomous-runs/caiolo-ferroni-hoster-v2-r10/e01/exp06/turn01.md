```python
from itertools import product
from functools import cache
from math import comb, prod
import numpy as np

@cache
def gaussian(n, k, q):
    if k < 0 or k > n:
        return 0
    if k == 0 or k == n:
        return 1
    return gaussian(n-1, k-1, q) + q**k * gaussian(n-1, k, q)

def flag_gamma(r, states, rank, extensions):
    states = sorted(states, key=rank)
    assert rank(states[0]) == 0
    paths = [{0: 1}]
    alpha = [0] * (1 << (r-1))
    alpha[0] = 1
    for j, t in enumerate(states[1:], 1):
        bit = 1 << (rank(t)-1)
        p = {}
        for i in range(j):
            s = states[i]
            if rank(s) >= rank(t):
                continue
            n = extensions(s, t)
            if n:
                for mask, a in paths[i].items():
                    k = mask | bit
                    p[k] = p.get(k, 0) + n*a
        for k, a in p.items():
            alpha[k] += a
        paths.append(p)
    beta = alpha[:]
    for i in range(r-1):
        for k in range(len(beta)):
            if k & (1 << i):
                beta[k] -= beta[k ^ (1 << i)]
    assert min(beta) >= 0
    g = [0] * ((r-1)//2+1)
    for s in range(1 << (r-2)):
        if not (s & (s << 1)):
            g[s.bit_count()] += beta[(len(beta)-1) ^ s]
    return tuple(g)

@cache
def distinct(b, qs, r, delete):
    states = [s for s in product(range(2), *(range(h+1) for h in b))
              if sum(s) < r and not (delete and s[0] and sum(s) == 1)]
    def ext(s, t):
        if any(x > y for x, y in zip(s, t)):
            return 0
        return prod(gaussian(h-a, k-a, q) * q**((1-t[0])*(k-a))
                    for h, a, k, q in zip(b, s[1:], t[1:], qs))
    return flag_gamma(r, states, sum, ext)

@cache
def equal_planes(m, q, delete):
    # i branches currently have projected dimension 1, j have dimension 2.
    rank = lambda s: s[0] + s[1] + 2*s[2]
    states = [(e,i,j) for e,i,j in product(range(2),range(7),range(4))
              if i+j <= m and e+i+2*j < 7 and not (delete and (e,i,j)==(1,0,0))]
    def ext(s, t):
        e,i,j = s
        f,I,J = t
        if e > f or J < j:
            return 0
        n = 0
        for w in range(min(i,J-j)+1):  # w old dimension-1 branches grow to 2
            u, v = I-i+w, J-j-w        # previously unused branches growing to 1,2
            if u >= 0 and u+v <= m-i-j:
                n += (comb(i,w)*comb(m-i-j,u)*comb(m-i-j-u,v)
                      *(q+1)**u*q**((1-f)*(u+2*v+w)))
        return n
    return flag_gamma(7, states, rank, ext)

def disc(g):
    if len(g) == 3:
        d,c,b = g
        return c*c-4*b*d
    d,c,b,a = g
    return b*b*c*c-4*a*c**3-4*b**3*d-27*a*a*d*d+18*a*b*c*d

def forward(A, axis):
    v = np.moveaxis(A, axis, 0)
    out = np.empty_like(v)
    for j in range(len(out)):
        out[j] = v[0]
        v = v[1:] - v[:-1]
    return np.moveaxis(out, 0, axis)

def extend(A, axis, size):
    v = np.moveaxis(forward(A,axis),axis,0)
    B = np.array([[comb(i,j) if j<=i else 0 for j in range(len(v))]
                  for i in range(size)],dtype=object)
    return np.moveaxis(np.tensordot(B,v,axes=(1,0)),0,axis)

def certificate(name, fn, base, degrees, delete):
    # Gamma degrees: per branch at most b + binom(b,2).
    # In the many-plane case, a rank <=6 flag uses <=6 branches
    # and has total q-degree <=12. Hence the indicated grids suffice.
    shape = tuple(v+1 for v in degrees)
    A = np.array([fn(*[a+j for a,j in zip(base,k)], delete)
                  for k in np.ndindex(shape)], dtype=object).reshape(shape+(-1,))
    power = 4 if A.shape[-1] == 4 else 2
    full = tuple(power*n+1 for n in degrees)
    G = A
    for axis, n in enumerate(full):
        G = extend(G,axis,n)
    # Independent off-interpolation-grid check of every gamma component.
    k = tuple(n-1 for n in full)
    assert tuple(G[k]) == fn(*[a+j for a,j in zip(base,k)],delete)
    D = disc(tuple(np.moveaxis(G,-1,0)))
    C = D
    for axis in range(len(full)):
        C = forward(C,axis)
    neg = [idx for idx in np.ndindex(full) if C[idx] < 0]
    z = (0,)*len(base)
    print(name, "deleted" if delete else "retained", "base",base,
          "gamma",tuple(G[z]),"disc",D[z], flush=True)
    print("  Newton grid",full,"positive",sum(v>0 for v in C.flat),
          "zero",sum(v==0 for v in C.flat),"negative",len(neg),
          "first negative",[(i,C[i]) for i in neg[:2]],
          "min evaluated disc",min(D.flat),flush=True)
    if neg:
        bad = [i for i in np.ndindex(full) if D[i]<0]
        if bad:
            i=bad[0]
            print("  NEGATIVE evaluation",tuple(a+j for a,j in zip(base,i)),
                  tuple(G[i]),D[i],flush=True)

planes = lambda x,y,z,d: distinct((2,2,2),tuple(sorted((x,y,z))),7,d)
spaces = lambda x,y,d: distinct((3,3),tuple(sorted((x,y))),6,d)
for d in (True,False):
    assert equal_planes(3,2,d) == planes(2,2,2,d)
    certificate("three planes",planes,(2,2,2),(3,3,3),d)
    certificate("two 3-spaces, rank 6",spaces,(2,2),(6,6),d)
    certificate("m equal planes, rank 7",equal_planes,(3,2),(6,12),d)
print("unequal example (2,4,16), deleted:",planes(2,4,16,True),
      "disc",disc(planes(2,4,16,True)))
```
