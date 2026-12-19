```python
from fractions import Fraction
from math import sqrt
import numpy as np
from scipy.linalg import eigvalsh

BITS = 72
Q = 1 << BITS
MILLION = 10**6

# Coefficients in ascending order.
def X(f):
    return [0] + f

def sub(f, g):
    a = f.copy()
    for j, v in enumerate(g):
        a[j] -= v
    return a

def mul(f, g):
    a = [0] * (len(f) + len(g) - 1)
    for i, u in enumerate(f):
        if u:
            for j, v in enumerate(g):
                a[i+j] += u*v
    return a

p = [[1], [0, 1]]
for _ in range(200):
    p.append(sub(X(p[-1]), p[-2]))

def head(k, h, d):
    # Arm of length h, hub with k leaves, then a handle of length j.
    # Omit the factor x^(k-1); for k=0 this inserts a harmless zero.
    H = {-1: X(p[h]), 0: sub(X(p[h+1]), [k*c for c in p[h]])}
    for j in range(1, d):
        H[j] = sub(X(H[j-1]), H[j-2])
    return H

def base(k, h, t, d):
    L, R = head(k, h, d), head(k, t, d)
    B = sub(mul(L[0], R[d-1]), mul(L[-1], R[d-2]))
    return L, R, B

def sign_at(f, a):
    # Sign at a/2^BITS; exploit bipartite parity, discarding only positive factors.
    deg = len(f)-1
    s, aa = f[-1], a*a
    for j in range(deg-2, -1, -2):
        s = s*aa + (f[j] << ((deg-j)*BITS))
    return (s > 0) - (s < 0)

def above(leaves, a):
    # Exact number of adjacency eigenvalues > a/Q, for a>0.
    # Eliminate all pendant leaves, then take Sturm variations on the spine.
    aa, bb, ab2 = a*a, Q*Q, (a*Q)**2
    prev, cur, last, changes = 0, 1, 1, 0
    for s in leaves:
        prev, cur = cur, (aa-s*bb)*cur - ab2*prev
        if cur:
            sg = 1 if cur > 0 else -1
            changes += sg != last
            last = sg
    return changes

def gap(f, leaves):
    # Floating point only proposes brackets. Inertia certifies root ranks;
    # every subsequent endpoint decision is an integer sign computation.
    N = len(leaves)
    A = np.zeros((N + sum(v > 0 for v in leaves),)*2)
    for j in range(N-1):
        A[j,j+1] = A[j+1,j] = 1
    e = N
    for j, s in enumerate(leaves):
        if s:
            A[j,e] = A[e,j] = sqrt(s)
            e += 1
    seeds = eigvalsh(A, subset_by_index=[e-2, e-1], check_finite=False)[::-1]
    roots = []
    for rank, seed in enumerate(seeds, 1):
        mid = int(float(seed)*Q)
        lo, hi = mid-(1 << 32), mid+(1 << 32)
        isolated = (lo > 0 and above(leaves, lo) == rank
                    and above(leaves, hi) == rank-1)
        if not isolated:
            lo, hi = 0, (max(leaves)+5)*Q
        while hi-lo > 1:
            a = (lo+hi)//2
            if isolated:
                s = sign_at(f, a)
                if s == 0:
                    lo = hi = a
                    break
                below = s == (-1)**rank
            else:
                below = above(leaves, a) >= rank
            if below:
                lo = a
            else:
                hi = a
        roots.append((lo, hi))
    (l1,u1),(l2,u2) = roots
    return l1-u2, u1-l2

def comet(n, k):
    d = n-2*k-1
    _, _, f = base(k, 0, 0, d)
    s = [0]*(d+1)
    s[0] = s[d] = k
    return gap(f, s)

def sites(k, m, d):
    L, R, B = base(k, m, m+1, d)
    XB = X(B)
    s = [0]*(d+2*m+2)
    s[m] = s[m+d] = k
    order = sorted(range(1, (d-1)//2+1), key=lambda i: (i != m, i))
    for i in order:
        f = sub(XB, mul(L[i-1], R[d-i-1]))
        s[m+i] = 1
        g = gap(f, s)
        s[m+i] = 0
        yield i, g

def ratio(g, G):
    return (Fraction(g[0], G[1]), Fraction(g[1], G[0]))

def scaled(r):
    return (r[0]*MILLION).__floor__(), (r[1]*MILLION).__ceil__()

for n in (37, 35, 36, 38, 39, 40, 41):
    comets = [comet(n,k) for k in range((n-2)//2+1)]
    win = min(range(len(comets)), key=lambda k: comets[k][1])
    G = comets[win]
    assert all(G[1] < v[0] for k,v in enumerate(comets) if k != win)
    if n == 37:
        print("SEED: winning comet k, 2^72 gap enclosure:", win, G)
        seed = sorted(sites(6,2,18), key=lambda pair: pair[1][0])
        assert all(a[1][1] < b[1][0] for a,b in zip(seed,seed[1:]))
        for i,g in seed:
            print("site, 2^72 gap enclosure, 10^6 ratio enclosure:",
                  i, g, scaled(ratio(g,G)))
    results = []
    m_admissible = m_best = 0
    for k in range((n-6)//2+1):
        for m in range((n-6)//2-k+1):
            d = n-2*k-2*m-3
            sg = dict(sites(k,m,d))
            if m in sg:
                m_admissible += 1
                m_best += all(sg[m][1] < v[0] for i,v in sg.items() if i != m)
            results.extend((ratio(g,G), (k,m,d,i), g) for i,g in sg.items())
    best = min(results, key=lambda a: a[0][1])
    possible = [a[1] for a in results if a[0][0] <= best[0][1]]
    print("ORDER",n,"comet k",win,"tested",len(results),
          "strict losses",sum(a[0][0] > 1 for a in results),
          "closest (k,m,d,i)",possible,
          "10^6 min ratio enclosure",scaled((min(a[0][0] for a in results),best[0][1])),
          "i=m certified best / admissible",m_best,m_admissible, flush=True)
```
