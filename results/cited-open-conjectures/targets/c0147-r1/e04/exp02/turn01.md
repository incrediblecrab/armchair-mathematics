```python
from collections import Counter
from functools import cache
from itertools import accumulate
from math import factorial, prod
import numpy as np

L = 24

def partitions(n, cap):
    if n == 0:
        yield ()
    for h in range(min(n, cap), 0, -1):
        for tail in partitions(n-h, h):
            yield (h,) + tail

def conjugate3(lam):
    return tuple(sum(h >= j for h in lam) for j in (1, 2, 3))

# Three-bead Murnaghan–Nakayama on conjugates. The two conjugation
# signs cancel in every character product in the Schur Gram matrix.
@cache
def character(beta, rho):
    if not rho:
        return int(beta == (2, 1, 0))
    total = 0
    for i, b in enumerate(beta):
        c = b - rho[0]
        if c < 0 or c in beta:
            continue
        new = tuple(sorted(beta[:i] + beta[i+1:] + (c,), reverse=True))
        total += (-1)**sum(c < a < b for a in beta) * character(new, rho[1:])
    return total

def charge(word):
    w = list(word)
    total = 0
    while 1 in w:
        pos, index = len(w), 0
        for x in (1, 2, 3):
            loc = [j for j, v in enumerate(w) if v == x]
            if not loc:
                break
            left = [j for j in loc if j < pos]
            if left:
                pos = left[-1]
            else:
                pos = loc[-1]
                index += 1
            total += index
            w[pos] = 0
    assert not any(w)
    return total

def kostka_charge(shape, content):
    a, b, c = shape
    m, h, _ = content
    ans = Counter()
    # (u,v) is the subshape occupied by 1's and 2's.
    for u in range(b, a+1):
        v = m+h-u
        if b >= v >= c and u >= m >= v:
            word = [3]*c + [2]*v + [3]*(b-v) + [1]*m + [2]*(u-m) + [3]*(a-u)
            ans[charge(word)] += 1
    return ans

def predecessors(lam):
    return {tuple(x for x in lam[:i] + (h-1,) + lam[i+1:] if x)
            for i, h in enumerate(lam) if i+1 == len(lam) or h > lam[i+1]}

def run(r):
    mu = (3,)*r + (2,2,1,1)
    n = sum(mu)
    pref = tuple(accumulate(mu)) + (n,)*n
    ideal = sorted(lam for lam in partitions(n, 3)
                   if all(x <= y for x,y in zip(accumulate(lam), pref)))
    assert ideal[-1] == mu
    m = len(ideal)
    classes = list(partitions(n, n))
    betas = [tuple(x+2-i for i,x in enumerate(conjugate3(lam))) for lam in ideal]
    X = np.array([[character(beta,rho) for rho in classes] for beta in betas], dtype=object)
    den = factorial(n)
    weights = []
    ones = []
    for rho in classes:
        mult = Counter(rho)
        z = prod(h**v * factorial(v) for h,v in mult.items())
        p = [den//z] + [0]*n
        for h in rho:
            for d in range(n, h-1, -1):
                p[d] -= p[d-h]
        weights.append(p)
        ones.append(mult[1])
    W = np.array(weights, dtype=object).T
    ones = np.array(ones, dtype=object)
    G, H = [], []
    for w in W:
        for dest, wt in ((G,w), (H,w*ones)):
            numerator = (X*wt) @ X.T
            assert np.all(numerator % den == 0)
            dest.append(numerator // den)
    assert np.array_equal(G[0], np.eye(m, dtype=int))

    # U+tV is the monic Schur vector of P_mu. Impose orthogonality
    # to every strictly lower Schur function, solving by q-degree.
    U = np.zeros((L,m), dtype=object)
    V = np.zeros_like(U)
    U[0,-1] = 1
    for d in range(L):
        for j in range(1, min(n,d)+1):
            U[d,:-1] -= G[j][:-1] @ U[d-j]
        for j in range(1, min(n,d)+1):
            V[d,:-1] -= G[j][:-1] @ V[d-j]
        for j in range(min(n,d)+1):
            V[d,:-1] -= H[j][:-1] @ U[d-j]

    A, B = U.copy(), V.copy()
    arms = [h-j for i,h in enumerate(mu) for j in range(1,h+1)
            if i+1 == len(mu) or mu[i+1] < j]
    for arm in arms:
        B[arm:] -= U[:L-arm]
    for _ in range(n):
        for d in range(1,L):
            A[d] += A[d-1]
            B[d] += B[d-1]

    targets = [(i,lam) for i,lam in enumerate(ideal[:-1]) if len(lam)>1 and lam[1]>=2]
    counts = Counter()
    best = None
    bestpos = None
    for i,lam in enumerate(ideal):
        K = kostka_charge(conjugate3(lam), conjugate3(mu))
        assert all(U[d,i] == K[d] for d in range(L)), (mu,lam,K,U[:,i])
        if lam != mu:
            N = len(predecessors(lam) & predecessors(mu))
            assert A[1,i] == N and B[0,i] == -N
    for i,lam in targets:
        for k in range(2,13):
            for d in range(k,2*k):
                a, b = int(A[d,i]), int(B[d-k,i])
                s = a+b
                counts["negative" if s<0 else "positive" if s>0 else "zero"] += 1
                if b < 0:
                    counts["negative_B"] += 1
                    counts["zero_with_negative_B"] += int(s==0)
                    rec = (s,k,d,lam,a,b)
                    if best is None or rec < best:
                        best = rec
                    if s>0 and (bestpos is None or rec < bestpos):
                        bestpos = rec
                if s < 0:
                    print("COUNTEREXAMPLE:",mu,lam,k,d,a,b,s)
    print("r, n, ideal size, nonhook targets, leg-zero arms:",r,n,m,len(targets),arms)
    print("counts:",dict(counts))
    print("min with negative B (sum,k,d,lambda,A_d,B_{d-k}):",best)
    if bestpos != best:
        print("min strictly positive with negative B:",bestpos)
    print("all t=0 charge and degree-one predecessor comparisons passed",flush=True)

for r in (2,3,4):
    run(r)
```
