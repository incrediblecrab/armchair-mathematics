```python
from itertools import product
from fractions import Fraction
from math import gcd
from time import monotonic
import numpy as np
from sympy import Matrix, Rational, gcdex

def cover(N, a, b):
    B = Matrix([[N,-a,-b],[0,1,0],[0,0,1]])
    odd = [j for j in range(3) if sum(B[:,j]) % 2]
    for j in odd[1:]:
        B[:,j] -= B[:,odd[0]]
    B[:,odd[0]] *= 2
    assert B.det() == 2*N
    return B

def labels(k):
    return np.array([v for v in product(range(-k,k+1), repeat=3)
                     if v > (0,0,0)], dtype=np.int64)

def cofactor(T):
    return np.stack([np.cross(T[:,(i+1)%3], T[:,(i+2)%3])
                     for i in range(3)], axis=1)

def lengths(T, L):
    return np.abs(L @ T.transpose(0,2,1)).sum(axis=2).min(axis=1)

def recover(T):
    M = Matrix(T.tolist())
    M[2,:] = M[2,:]/2
    N = abs(int(M.det()))
    A = M.adjugate()
    x,y,z = map(int,A[:,0])
    if x == y == 0:
        s = Matrix([[0,0,z]])
    else:
        i,j,g = gcdex(x,y)
        k,l,d = gcdex(g,z)
        assert d == 1
        s = Matrix([[i*k,j*k,l]])
    w = s*A
    assert w[0] == 1
    a,c = int(w[1])%N, int(w[2])%N
    assert N%4 == 2 and a%2 and c%2 == 0
    b = c//2
    if b%2:
        b += N//2
    B = cover(N,a,b)
    U = B.inv()*Matrix(T.tolist())
    assert all(v.is_Integer for v in U) and abs(U.det()) == 1
    return N,a,b,B

def certificate(T,p,q):
    N,a,b,B = recover(T)
    L = np.array([v for v in product(range(-4,5),range(-3,4),range(-3,4))
                  if v > (0,0,0)], dtype=np.int64)
    print("N,a,b =", (N,a,b), "B =", B.tolist())
    for S, target in [(B,p),(B.adjugate().T,q)]:
        Rt,Ut = S.T.lll_transform(delta=Rational(3,4))
        R,U = Rt.T,Ut.T
        assert S*U == R and abs(U.det()) == 1
        vv = L @ np.array(R.tolist(),dtype=np.int64).T
        nn = np.abs(vv).sum(axis=1)
        i = int(nn.argmin())
        assert nn[i] == target
        print("U =", U.tolist(), "R =", R.tolist(), "label =", L[i].tolist(),
              "vector =", vv[i].tolist(), "F =", target)
    print("product =",Fraction(p*q,2*N),flush=True)

# Search local integer deformations of the best shapes found in the global scan.
# Only count actual checkerboard covers: z even, x=y mod 2, det=4 mod 8,
# and projection onto (y,z/2) surjective. recover() constructs the congruence.
sources = [(986,223,408),(256,10,67),(1376,62,321),(272,26,96),
           (1004,88,257),(552,80,103),(258,35,84)]
P0 = np.array([[0,1,1],[0,1,1],[0,0,0]],dtype=np.int64)
seeds = []
for N,a,b in sources:
    R = np.array(cover(N,a,b).T.lll(delta=Rational(3,4)).T.tolist(),dtype=np.int64)
    even = next(j for j in range(3) if not (R[j]%2).any())
    R = R[[j for j in range(3) if j!=even]+[even]]
    seeds.append((str((N,a,b)), R, R%2))
seeds.append(("Minkowski neighborhood",np.array([[3,-2,1],[-2,1,3],[1,3,-2]]),P0))

offsets = 2*np.array(list(product((-1,0,1),repeat=9)),dtype=np.int64).reshape(-1,3,3)
L1 = labels(1)
best = Fraction(1474,493)
wbest = None
ties = total = 0
start = monotonic()
for name, R, P in seeds:
    checked = equal = 0
    local = Fraction(0)
    for m in range(1,34):
        center = m*R
        center -= (center-P)%2
        for off in np.array_split(offsets,6):
            T = center + off
            C = cofactor(T)
            d = np.abs((T[:,0]*C[:,0]).sum(axis=1))
            keep = (d>48) & (d%8==4) & (np.gcd.reduce(np.abs(C[:,0])//2,axis=1)==1)
            T,C,d = T[keep],C[keep],d[keep]
            checked += len(d)
            if not len(d):
                continue
            p,q = lengths(T,L1),lengths(C,L1)
            # Small label boxes initially give upper bounds: discarding below
            # the threshold cannot discard a hit. For survivors, certify the
            # necessary box directly using |label_i| <= length*max_j |inverse_ij|.
            threshold = max(local,Fraction(29,10))
            keep = p*q*threshold.denominator >= d*threshold.numerator
            T,C,d,p,q = T[keep],C[keep],d[keep],p[keep],q[keep]
            if not len(d):
                continue
            for k in range(1,20):
                unfinished = ((p*C.__abs__().max(axis=(1,2)) >= (k+1)*d) |
                              (q*T.__abs__().max(axis=(1,2)) >= (k+1)*d))
                if not unfinished.any():
                    break
                L = labels(k+1)
                p[unfinished] = lengths(T[unfinished],L)
                q[unfinished] = lengths(C[unfinished],L)
            else:
                raise ArithmeticError("coefficient bound did not close")
            score = p*q
            equal += int(np.count_nonzero(score==3*d))
            # Compare fractions exactly; no products of two determinants needed.
            for i in np.flatnonzero(score*threshold.denominator >= d*threshold.numerator):
                r = Fraction(int(score[i]),int(d[i]))
                local = max(local,r)
                if r > best or (r==best and (wbest is None or d[i]<wbest[3])):
                    best = r
                    wbest = (T[i].copy(),int(p[i]),int(q[i]),int(d[i]))
                if r > 3:
                    print("STRICT HIT; seed and scale:",name,m)
                    certificate(T[i],int(p[i]),int(q[i]))
                    raise SystemExit
        if monotonic()-start > 225:
            break
    total += checked
    ties += equal
    print("seed",name,"scales 1..",m,"eligible parameterized bases",checked,
          "best >= 29/10",str(local),"equalities",equal,flush=True)
    if monotonic()-start > 225:
        break
print("total",total,"equality occurrences",ties,"best including previous scan",str(best))
if wbest is not None:
    certificate(*wbest[:3])
```
