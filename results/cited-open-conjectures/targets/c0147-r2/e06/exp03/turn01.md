```python
from functools import cache
from fractions import Fraction
from itertools import accumulate
from collections import Counter
from math import factorial, prod
import numpy as np
from sympy import nextprime

n = 18
sources = [(6, 4, 4, 3, 1), (6, 5, 3, 2, 2)]

def partitions(n, cap):
    if n == 0:
        yield ()
    for a in range(min(n, cap), 0, -1):
        for tail in partitions(n-a, a):
            yield (a,) + tail

parts = sorted(partitions(n, n))
prefix = {l: tuple(accumulate(l + (0,)*(n-len(l)))) for l in parts}

@cache
def strips(l, r):
    L = len(l)
    beads = tuple(a + L-1-i for i, a in enumerate(l))
    out = []
    for i, b in enumerate(beads):
        t = b-r
        if t < 0 or t in beads:
            continue
        moved = sorted(beads[:i] + beads[i+1:] + (t,), reverse=True)
        s = tuple(x-(L-1-j) for j, x in enumerate(moved))
        out.append((tuple(a for a in s if a), (-1)**sum(t < x < b for x in beads)))
    return out

@cache
def chi(l, rho):
    if not rho:
        return int(not l)
    return sum(sign*chi(s, rho[1:]) for s, sign in strips(l, rho[0]))

C = np.array([[chi(l, r) for r in parts] for l in parts], dtype=np.int64)
classsize = [factorial(n)//prod(a**m*factorial(m) for a,m in Counter(r).items())
             for r in parts]
assert np.all((C*C*np.array(classsize, dtype=np.int64)).sum(axis=1) == factorial(n))

def inverse_mod(A, p):
    s = len(A)
    B = np.concatenate((A.copy(), np.eye(s, dtype=np.int64)), axis=1)
    for i in range(s):
        hits = np.flatnonzero(B[i:,i])
        if not len(hits):
            return None
        j = i + int(hits[0])
        if j != i:
            B[[i,j]] = B[[j,i]]
        B[i] = B[i]*pow(int(B[i,i]), -1, p) % p
        factors = B[:,i].copy()
        factors[i] = 0
        B = (B - factors[:,None]*B[i]) % p
    return B[:,s:]

def moments(mu, k):
    ids = [i for i,l in enumerate(parts)
           if all(x <= y for x,y in zip(prefix[l], prefix[mu]))]
    labels = [parts[i] for i in ids]
    assert labels[-1] == mu
    X = C[ids]
    Xe = X.astype(object)
    h = [row-j + k*(1+sum(a >= j for a in mu[i+1:]))
         for i,row in enumerate(mu) for j in range(1,row+1)]
    D = sum(a-1 for a in h)

    # v = u/2. Columns are V_j = 2^j M_j for j = 0,2,4.
    # The centered diagonal is product sinh(hv)/sinh(v).
    g = prod(h)
    S = sum(a*a-1 for a in h)
    T = sum(a**4-1 for a in h)
    assert g*S % 3 == 0 and g*(5*S*S-2*T) % 15 == 0
    diag = [g, g*S//3, g*(5*S*S-2*T)//15]

    # Remove the common exponential from (2.1). The remaining part
    # per cycle r is sinh(rv)/sinh(krv). Clear 15*n!*k^n globally.
    w = [[], [], []]
    for r,cs in zip(parts, classsize):
        a = cs*k**(n-len(r))
        b = (1-k*k)*sum(t*t for t in r)
        c = (k**4-1)*sum(t**4 for t in r)
        for v, col in zip((15*a, 5*a*b, a*(5*b*b+2*c)), w):
            col.append(v)
    we = [np.array(col, dtype=object) for col in w]

    size = len(labels)
    residues = [[0]*3 for _ in labels]
    Q, p = 1, 2**22
    for _ in range(30):
        p = int(nextprime(p))
        Xm = X % p
        H0,H2,H4 = [((Xm*np.array([a%p for a in col], dtype=np.int64) % p)
                       @ Xm.T) % p for col in w]
        inv = inverse_mod(H0[:-1,:-1], p)
        if inv is None:
            continue
        Y = np.zeros((size,3), dtype=np.int64)
        for j in range(3):
            Y[-1,j] = diag[j] % p
            rhs = H0[:-1,-1]*Y[-1,j] % p
            if j == 1:
                rhs = (rhs + H2[:-1]@Y[:,0]) % p
            if j == 2:
                rhs = (rhs + 6*((H2[:-1]@Y[:,1]) % p) + H4[:-1]@Y[:,0]) % p
            Y[:-1,j] = -(inv@rhs) % p
        iq = pow(Q, -1, p)
        for row, y in zip(residues, Y.tolist()):
            for j in range(3):
                row[j] += Q*(((y[j]-row[j])*iq) % p)
        Q *= p
        V = np.array([[a if 2*a <= Q else a-Q for a in row] for row in residues],
                     dtype=object)
        if V[-1].tolist() != diag:
            continue

        # Exact integer residual, not a modular stopping heuristic.
        B = Xe.T @ V
        R = np.column_stack((we[0]*B[:,0],
                             we[0]*B[:,1] + we[1]*B[:,0],
                             we[0]*B[:,2] + 6*we[1]*B[:,1] + we[2]*B[:,0]))
        if np.all(Xe[:-1] @ R == 0):
            return D, labels, V.tolist()
    raise ArithmeticError("CRT did not certify the solution")

for mu in sources:
    for k in (2,3):
        D, labels, V = moments(mu, k)
        assert D == {2:98, 3:141}[k]
        grid = [i*i for i in range(D%2, D+1, 2)]
        stats = Counter()
        failures = []
        ratios = []
        for l,(a,b,c) in zip(labels,V):
            if len(l) < 2 or l[1] == 1:
                continue
            stats["tested"] += 1
            if a == b == c == 0:
                stats["zero_triple"] += 1
            basic = [a,b,c,a*c-b*b,D*D*b-c]
            # All adjacent lattice inequalities for y=(2d-D)^2, plus
            # the upper chord. Includes the proposed integer/half-integer tests.
            lattice = [b-grid[0]*a, grid[-1]*a-b,
                       (grid[0]+grid[-1])*b-grid[0]*grid[-1]*a-c]
            lattice += [c-(x+y)*b+x*y*a for x,y in zip(grid,grid[1:])]
            if min(basic) < 0 or min(lattice) < 0:
                failures.append((l,(a,b,c),min(basic),min(lattice)))
            if min(basic+lattice) > 0:
                stats["all_strict"] += 1
            if a*c > 0 and b > 0:
                ratios.append((Fraction(b*b,a*c),Fraction(c,D*D*b),l))
        print("mu,k,D:",mu,k,D,"counts:",dict(stats),"failed:",len(failures))
        if failures:
            print("failed targets and scaled moments:", failures[:8])
        if ratios:
            t = max(ratios,key=lambda z:z[0])
            u = max(ratios,key=lambda z:z[1])
            print("max M2^2/(M0*M4):",t[0],"at",t[2],
                  "; max 4*M4/(D^2*M2):",u[1],"at",u[2])
        l = (5,4,4,3,2)
        print("sample lambda:",l,"(M0,4M2,16M4):",V[labels.index(l)],flush=True)
```
