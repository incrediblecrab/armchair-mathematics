```python
from collections import defaultdict
from functools import cache
from itertools import permutations, product
from math import prod
from hashlib import sha256
import sympy as sp

t = sp.Symbol("t")
def poly(low_first):
    return sp.Poly.from_list(list(reversed(low_first)) or [0], t, domain=sp.ZZ)

# Pack only the constant-term inputs and moments, not the determinants.
# Delta has coefficient l1 norm <= 2^48. A Whittaker pattern has six
# free entries <= 16, and its three branching weights have l1 norm
# <= 2^(3*16) together. The test monomial has at most 24 permutations.
BITS = 160
BASE = 1 << BITS
assert 24 * 2**48 * 17**6 * 2**48 < BASE // 2

def unpack(v):
    ds = []
    while v:
        a = v % BASE
        if a >= BASE // 2:
            a -= BASE
        ds.append(a)
        v = (v - a) >> BITS
    return poly(ds)

def delta(k):
    D = {(0, 0, 0, 0): 1}
    for a in range(k):
        for i, j in permutations(range(4), 2):
            E = D.copy()
            for u, v in D.items():
                z = list(u)
                z[i] += 1
                z[j] -= 1
                z = tuple(z)
                E[z] = E.get(z, 0) - (v << (a * BITS))
            D = {u: v for u, v in E.items() if v}
    return D

@cache
def gaussian(n, b):
    if b == 0 or b == n:
        return 1
    return gaussian(n-1, b) + (gaussian(n-1, b-1) << ((n-b)*BITS))

@cache
def branches(A, size):
    out = []
    for U in product(*(range(y, x+1) for x, y in zip(A, A[1:]))):
        if sum(U) == size:
            w = prod(gaussian(x-y, x-z) for x, y, z in zip(A, A[1:], U))
            out.append((U, w))
    return out

@cache
def whittaker(A, content):
    assert len(A) == len(content) and sum(A) == sum(content)
    if any(sum(content[:i]) > sum(A[:i]) for i in range(1, len(A))):
        return 0
    if len(A) == 1:
        return 1
    return sum(w * whittaker(U, content[:-1])
               for U, w in branches(A, sum(content[:-1])))

# In four variables these are precisely the degree-six monomials
# dominated by (3,2,1,0). The Gram cofactors construct a scalar
# multiple of P_(3,2,1) by orthogonalizing against the last three.
S = [(3,2,1,0), (3,1,1,1), (2,2,2,0), (2,2,1,1)]
orb = [sorted(set(permutations(s))) for s in S]

def minor3(M):
    (a,b,c), (d,e,f), (g,h,i) = M
    return a*(e*i-f*h) - b*(d*i-f*g) + c*(d*h-e*g)

@cache
def hook(r, k):
    A = tuple(r+s for s in S[0])  # lambda prime
    H = poly([1])
    for i, x in enumerate(A):
        for j in range(x):
            arm_lambda = sum(y > j for y in A[i+1:])
            H *= poly([1] * (k*arm_lambda + x-j))
    return H

def moment(D, r, A, i):
    weights = defaultdict(int)
    target = tuple(r+x for x in S[i])
    for d, v in D.items():
        w = tuple(x-y for x, y in zip(target, d))
        if min(w) >= 0 and max(w) <= A[0]:
            weights[tuple(sorted(w, reverse=True))] += v
    return unpack(len(orb[i]) * sum(v * whittaker(A, w)
                                     for w, v in weights.items() if v))

digest = sha256()
total_positive = total_negative = total_holes = 0
print("r e k | support | first three, last three | negatives holes | C(1)", flush=True)
for k in (2, 3, 4):
    D = delta(k)
    G = [[unpack(len(orb[i]) * sum(
              D.get(tuple(x-y for x, y in zip(S[i], u)), 0) for u in O))
          for O in orb] for i in range(4)]
    assert G == [list(row) for row in zip(*G)]
    cof = [(-1)**j * minor3([row[:j] + row[j+1:] for row in G[1:]])
           for j in range(4)]
    den = sum(x*y for x,y in zip(G[0], cof))
    assert den.eval(0) == 24**4
    assert all(sum(x*y for x,y in zip(row,cof)).is_zero for row in G[1:])
    for r in (4, 6):
        for e in (-1, 0, 1):
            A = (2*r+3-e, r+2+e, r+1, 0)
            b = [moment(D, r, A, i) for i in range(4)]
            num = hook(r,k) * sum(x*y for x,y in zip(b,cof))
            C = num.exquo(den)
            assert C*den == num
            a = list(map(int, reversed(C.all_coeffs())))
            lo = next(i for i,v in enumerate(a) if v)
            hi = len(a)-1
            neg = [(i,v) for i,v in enumerate(a) if v < 0]
            holes = a[lo:].count(0)
            total_positive += sum(v > 0 for v in a)
            total_negative += len(neg)
            total_holes += holes
            digest.update(f"{r},{e},{k}:".encode())
            digest.update((",".join(map(str,a))+"\n").encode())
            print(r,e,k, (lo,hi), a[lo:lo+3], a[-3:], len(neg), holes, sum(a), flush=True)
            if neg:
                print("CANDIDATE lambda'=", tuple(r+x for x in S[0]),
                      "mu'=", A[:-1], "k=", k, "(degree,coefficient)=", neg[0], flush=True)
print("positive, negative, internal zero:", total_positive,total_negative,total_holes)
print("SHA256 of full coefficient vectors:", digest.hexdigest())
```
