```python
from itertools import permutations
from math import gcd, lcm
import numpy as np
import sympy as sp

E = tuple(range(5))
A = [p for p in permutations(E)
     if sum(p[i] > p[j] for i in E for j in range(i+1, 5)) % 2 == 0]
def conj(x, g):
    return tuple(g[x[g.index(i)]] for i in E)

def derivative(a, d, T):
    # Derivative of square-minus-identity at a/d, scaled by d; append augmentation.
    n = len(a)
    J = np.vstack((-d*np.eye(n, dtype=np.int64), np.ones(n, dtype=np.int64)))
    for j in range(n):
        np.add.at(J[:,j], T[:,j], a)
        np.add.at(J[:,j], T[j,:], a)
    return J

def lifts(mask, T, sq, depth):
    n = len(T)
    ix = np.arange(n)
    v = (mask >> ix) & 1
    J = derivative(v, 1, T) % 2
    piv, ker = {}, [0]
    for j, c in enumerate(map(int, (1 << np.arange(n+1)) @ J)):
        h = 1 << j
        while c and (i := c.bit_length()-1) in piv:
            t, b = piv[i]
            c, h = c^t, h^b
        if c:
            piv[c.bit_length()-1] = (c,h)
        else:
            ker += [t^h for t in ker]
    U = v[None,:]
    for k in range(1, depth):
        M = 1 << k
        diff = U-sq(U)
        assert np.all(diff % M == 0) and np.all(U.sum(axis=1) % M == 0)
        rhs = (((diff//M) & 1) @ (1 << ix)) | (((-U.sum(axis=1)//M) & 1) << n)
        h = np.zeros_like(rhs)
        for i in sorted(piv, reverse=True):
            on = (rhs >> i) & 1
            rhs ^= on * piv[i][0]
            h ^= on * piv[i][1]
        ok = rhs == 0
        H = (h[ok,None] ^ np.array(ker)).ravel()
        U = np.repeat(U[ok], len(ker), axis=0) + M*((H[:,None] >> ix) & 1)
    return U

def detects_primitive(A, M):
    # Does A*x = 0 mod M force every coordinate of x to be even?
    B = A % M
    while B.shape[1]:
        nz = np.argwhere(B % 2)
        if not len(nz):
            if M == 2:
                return False
            B, M = B//2, M//2
            continue
        i,j = nz[0]
        B[[0,i]] = B[[i,0]]
        B[:,[0,j]] = B[:,[j,0]]
        unit = pow(int(B[0,0]), -1, M)
        B = (B[1:,1:] - unit*B[1:,0,None]*B[0,None,1:]) % M
    return True

def contained(p, e, template, M=None):
    # Is p/e on the rational point or line, exactly or modulo an odd-denominator modulus 2^k?
    a,d,b,j = template
    if j is None:
        dif = [e*x-d*y for x,y in zip(a,p)]
    else:
        dif = [(e*x-d*y)*b[j] + (d*p[j]-e*a[j])*t for x,y,t in zip(a,p,b)]
    return all(x == 0 if M is None else x % M == 0 for x in dif)

jobs = [((0,2,1,4,3), [0x497,0x7f7,0x1573,0x37f7,0x28c,0x9]),
        ((0,1,3,4,2), [0x5176,0x75ffe])]
depth = 10
for seed, masks in jobs:
    K = sorted({conj(seed,g) for g in A})
    n = len(K)
    T = np.array([[K.index(conj(x,y)) for y in K] for x in K])
    pre = np.argsort(T,axis=0)
    def sq(U):
        return np.einsum('bzy,by->bz',U[:,pre],U)
    for mask in masks:
        U = lifts(mask,T,sq,depth)
        M = 1 << depth
        assert np.all((sq(U)-U) % M == 0) and np.all(U.sum(axis=1) % M == 0)
        points = set()
        for d in range(1,64,2):
            V = (d*U+M//2) % M - M//2
            V = V[V.sum(axis=1) == 0]
            V = V[np.einsum('bi,bi->b',V[:,pre[0,:]],V) == d*V[:,0]]
            for row in V[np.all(sq(V) == d*V, axis=1)]:
                a = tuple(map(int,row))
                if gcd(d,*a) == 1:
                    points.add((a,d))
        templates = []
        unresolved = 0
        for a,d in sorted(points,key=lambda P:(max(map(abs,P[0])),P[1],P[0])):
            if any(contained(a,d,t) for t in templates):
                continue
            if unresolved >= 60:
                continue
            ker = sp.Matrix(derivative(np.array(a),d,T)).nullspace()
            if not ker:
                templates.append((a,d,None,None))
            elif len(ker) == 1:
                b = ker[0] * lcm(*(int(x.q) for x in ker[0]))
                b = tuple(map(int,b))
                c = gcd(*b)
                b = tuple(x//c for x in b)
                bb = [0]*n
                for i in range(n):
                    for j in range(n):
                        bb[T[i,j]] += b[i]*b[j]
                if not any(bb):
                    j = next(i for i in range(n) if b[i] % 2)
                    templates.append((a,d,b,j))
                else:
                    unresolved += 1
            else:
                unresolved += 1
        print("n",n,"mask",hex(mask),"exact rational samples",len(points),
              "point/line templates",len(templates),"nonlinear/singular samples examined",unresolved,
              flush=True)
        for it,t in enumerate(templates):
            a,d,b,j = t
            # Primitive b: an integral point requires d times the line parameter to be integral.
            offsets = [0] if j is None and d == 1 else [] if j is None else [
                s for s in range(d) if all((x+s*y)%d == 0 for x,y in zip(a,b))]
            if it < 6:
                print(" template",it,"a/d",a,d,"direction",b,"integral offsets",offsets,flush=True)
            for s in offsets:
                z = np.array(a) if j is None else (np.array(a)+s*np.array(b))//d
                if not np.any(z) and j is not None:
                    z += np.array(b)
                assert np.any(z) and z.sum() == 0 and np.array_equal(sq(z[None,:])[0],z)
                print("EXACT INTEGER HIT",K,z.tolist(),"sum",int(z.sum()),
                      "square-minus-u",(sq(z[None,:])[0]-z).tolist(),flush=True)
        # An integer solution reduces to one of these projected balls. In a ball on a
        # line, match its anchor coordinate exactly, giving a rational solution y in
        # the same ball. If e=u-y != 0, e/2^valuation(e) is primitive with anchor zero.
        # The exact quadratic identity J(y)e + e*e = 0 then contradicts the rank test.
        # For an isolated point no anchor is needed.
        for k in (3,4,5,6):
            M = 1 << k
            bins = {tuple(map(int,r)) for r in U % M}
            covered = 0
            for p in bins:
                for t in templates:
                    if not contained(p,1,t,M):
                        continue
                    J = derivative(np.array(p),1,T)
                    if t[3] is not None:
                        J = np.delete(J,t[3],axis=1)
                    if detects_primitive(J,M):
                        covered += 1
                        break
            print("  projected from mod 1024 to mod",M,": balls",len(bins),
                  "proved contained in exact templates",covered,flush=True)
            if covered == len(bins):
                break
```
