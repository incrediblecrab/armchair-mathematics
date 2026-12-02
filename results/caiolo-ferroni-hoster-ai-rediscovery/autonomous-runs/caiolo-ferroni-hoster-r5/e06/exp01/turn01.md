```python
from math import comb, lcm, ceil, log
from functools import cache
from fractions import Fraction
from collections import Counter
import numpy as np
from scipy.optimize import linprog

def C(n, k):
    return comb(n, k) if 0 <= k <= n else 0

def add(v, p, a):
    if a:
        for i, t in enumerate(p):
            v[i] += a*t

@cache
def band(p, gap, augmented):
    # Propositions 4.6 and 4.7: signed F_lower times [gap+1] or [gap].
    width = gap + int(augmented)
    s = 1 if gap % 2 else -1
    v = [0]*(len(p)+width-1)
    w = 0
    for i in range(len(v)):
        if i < len(p):
            w += p[i]
        if i >= width:
            w -= p[i-width]
        v[i] = s*w
    return tuple(v)

@cache
def boolean(k):
    if not k:
        return (1,)
    v = [0]*(k+1)
    for j in range(k):
        add(v, band(boolean(j), k-j, True), C(k,j))
    return tuple(v)

@cache
def product(d,h,b):
    # F* of L(U_{d,h}) x Boolean(b), grouped by the two flat sizes.
    k = d+b
    v = [0]*(k+1)
    for a in range(d):
        for j in range(b+1):
            add(v, band(boolean(a+j), k-a-j, True), C(h,a)*C(b,j))
    for j in range(b):
        add(v, band(product(d,h,j), b-j, True), C(b,j))
    return tuple(v)

def gamma(v):
    r = len(v)
    assert v == v[::-1]
    w = v.copy()
    g = []
    for i in range((r-1)//2+1):
        a = w[i]
        g.append(a)
        for j in range(r-2*i):
            w[i+j] -= a*C(r-1-2*i,j)
    assert not any(w)
    return tuple(g)

def table(r,n):
    u = [0]*r
    for k in range(r):
        add(u, band(boolean(k), r-k, False), C(n,k))
    types, deltas = [], []
    for d in range(2,r):
        for e in range(1,n-r+1):
            h,o = d+e,n-d-e
            v = [0]*r
            for k in range(d,r):
                lost = sum(C(h,a)*C(o,k-a) for a in range(d,k+1))
                add(v, band(boolean(k),r-k,False), -lost)
            for b in range(r-d):
                add(v, band(product(d,h,b),r-d-b,False), C(o,b))
            types.append((d,h))
            deltas.append(gamma(v))
    return gamma(u), types, deltas

def weights(r,n,types):
    # A k-set is charged if it contains >=d+j block elements,
    # k=r+2j-1. Two charges force intersection >=d_i+d_j-r+1.
    levels = [(r,1)] + [(k,(k-r+1)//2) for k in range(n+1) if (k-r)%2]
    den = [C(n,k) for k,j in levels] + [1,1]
    L = lcm(*den)
    W = []
    for d,h in types:
        col = [sum(C(h,a)*C(n-h,k-a)
                   for a in range(max(0,d+j,k-(n-h)), min(k,h)+1))
               for k,j in levels]
        col += [int(2*d<r),int(2*(h-d)>n-r)]
        W.append(tuple(a*(L//b) for a,b in zip(col,den)))
    return L,W

def ev(g,p,q):
    # q^deg(G) G(-p/q)
    a, f = g[-1], q
    for b in g[-2::-1]:
        a = b*f-p*a
        f *= q
    return a

def certify(U, losses, W, L):
    # U>0, signed mixed evaluation = U - dot(counts, losses).
    ids = [i for i,z in enumerate(losses) if z>0]
    if not ids:
        return "zero"
    if any(all(U*W[i][j] > L*losses[i] for i in ids)
           for j in range(len(W[0]))):
        return "one-row"
    # Seek nonnegative row multipliers with sum < 1 which majorize loss/U.
    # Floating LP only proposes them; exact integer inequalities certify.
    scale = [max(W[i]) for i in ids]
    A = np.array([[a/s for a in W[i]] for i,s in zip(ids,scale)])
    b = np.array([(L*losses[i])/(U*s) for i,s in zip(ids,scale)])
    sol = linprog(np.ones(A.shape[1]), A_ub=-A, b_ub=-b,
                  bounds=(0,None), method="highs")
    if not sol.success or sol.fun >= 1:
        return None
    Q = 10**12
    y = [max(0,ceil(a*Q))+10 for a in sol.x]
    if sum(y)>=Q:
        return None
    nz = [(j,a) for j,a in enumerate(y) if a]
    if all(U*sum(a*W[i][j] for j,a in nz) >= L*Q*losses[i] for i in ids):
        return "dual"
    return None

grid = sorted({Fraction(j,16)*Fraction(2)**e for e in range(-23,7)
               for j in range(16,32)})
print("Example 4.4 gamma:",table(3,4)[0],flush=True)
for r in range(9,17):
    done, modes, fails, samples = [], Counter(), Counter(), []
    for c in range(8,25):
        n = r+c
        u,T,D = table(r,n)
        m = len(u)-1
        L,W = weights(r,n,T)
        # Numerical roots only order trial cuts. The sign and degree argument is exact.
        roots = sorted(-a.real for a in np.roots(u[::-1]))
        assert len(roots)==m and roots[0]>0
        cuts, missing = [], []
        for j in range(1,m):
            sign = (-1)**j
            trials = [a for a in grid if roots[j-1]<float(a)<roots[j]]
            trials.sort(key=lambda a:abs(2*log(float(a))-log(roots[j-1]*roots[j])))
            for t in trials:
                p,q=t.numerator,t.denominator
                U=sign*ev(u,p,q)
                if U<=0:
                    continue
                z=[-sign*ev(v,p,q) for v in D]
                mode=certify(U,z,W,L)
                if mode:
                    modes[mode]+=1
                    cuts.append(str(t))
                    break
            else:
                missing.append(j)
        if not missing:
            done.append(c)
            if c in (8,24):
                samples.append((c,cuts))
        else:
            fails[tuple(missing)]+=1
        if (r,c)==(9,8):
            # Two explicit disjoint blocks of sizes 7,9, ranks 4,6.
            a,b=(D[T.index(t)] for t in [(4,7),(6,9)])
            print("anchor r=9 n=17 d,h=(4,7),(6,9):",
                  tuple(x+y+z for x,y,z in zip(u,a,b)),flush=True)
    print("r",r,"certified coranks",done,"failed gaps",dict(fails),
          "certificates",dict(modes),"sample cut magnitudes",samples,flush=True)
```
