```python
import numpy as np
import sympy as sp
from math import comb
from fractions import Fraction as F
from collections import Counter
from time import monotonic

x = sp.Symbol("x")
start = monotonic()

def parts(mask, n):
    return tuple(i for i in range(n, 0, -1) if mask & (1 << (i-1)))

def diagram(s):
    return sum(((1 << a)-1) << (16*i+i) for i,a in enumerate(s))

def connected(lam, mu):
    rows = [(i, i+(mu[i] if i<len(mu) else 0), i+a-1)
            for i,a in enumerate(lam) if i>=len(mu) or a>mu[i]]
    return all(j==i+1 and max(l,s)<=min(r,t)
               for (i,l,r),(j,s,t) in zip(rows,rows[1:]))

def skip(lam,mu):
    return (lam==(9,8,6,5,3,2,1) and len(mu)==3 and
            mu[0] in (5,6,7) and mu[1] in (3,4) and mu[2] in (1,2))

def moment(h,p,r):
    a, s = F(1), F(0)
    for i,hi in enumerate(h):
        s += hi*a
        a *= F(p+i+1,p+r+i+2)
    return s  # linear coefficient divided by Beta(p+1,r+1)

def certify_mixed(h):
    P = sp.Poly.from_list(h[::-1],x)
    Q = P
    for f in (sp.Poly(x,x),sp.Poly(x-1,x)):
        while Q.rem(f).is_zero:
            Q = Q.exquo(f)
    bits = 12
    while True:
        roots = Q.intervals(inf=0,sup=1,eps=sp.Rational(1,2**bits))
        pts = [sp.S.Zero]+[v for ((l,r),_) in roots for v in (l,r)]+[sp.S.One]
        gaps = list(zip(pts[::2],pts[1::2]))
        if all(l<r for l,r in gaps):
            break
        bits *= 2
    for l,r in gaps:
        t = (l+r)/2
        if P.eval(t)<0:
            return roots,F(int(t.p),int(t.q))
    return roots,None

def test_width(w):
    # In the width-w staircase the states before the mark are indexed by
    # u, and those after it by (w,v), with u,v of width at most w-1.
    n = 1 << (w-1)
    S = [parts(i,w-1) for i in range(n)]
    Ds = [diagram(s) for s in S]
    outer = [(w,)+s for s in S]
    X = np.empty((n,n),dtype=object)
    valid = np.zeros((n,n),dtype=bool)
    ignored = 0
    for i,s in enumerate(S):
        t = diagram(s[1:])
        X[i] = [int((t & ~d)==0) for d in Ds]
        for j in np.flatnonzero(X[i]):
            if connected(outer[j],s):
                if skip(outer[j],s):
                    ignored += 1
                else:
                    valid[i,j] = True
    groups = {}
    for u,s in enumerate(S):
        for i,k in enumerate(s+(0,)):
            if k+1 >= w or (i and s[i-1] <= k+1):
                continue
            v = u ^ (1<<k) ^ ((1<<(k-1)) if k else 0)
            groups.setdefault((i,k+1),[]).append((u,v))
    groups = [np.array(groups[c],dtype=int).T for c in sorted(groups)]

    def inv_left(H):
        for u,v in groups:
            H[u,:] -= H[v,:]
        return H

    # (1-x) Z K + x K Z = X, from the marked-chain binomial sum.
    # Hence H_0=Z^{-1}X and H_{i+1}=H_i-Z^{-1}H_i Z.
    H = inv_left(X.copy())
    coeff = []
    deg = np.full((n,n),-1,dtype=np.int16)
    while np.any(H):
        deg[H!=0] = len(coeff)
        coeff.append(H)
        T = H.copy()
        for u,v in groups:
            T[:,v] += T[:,u]
        H = H - inv_left(T)
        assert len(coeff)<=w*(w+1)//2
    assert np.count_nonzero(deg>=0)==np.count_nonzero(valid)+ignored
    assert np.all(deg[valid]>=0)

    mixed = {}
    degree_hist = Counter()
    best = (-1,None)
    check = None
    for d in range(len(coeff)):
        rows,cols = np.where(valid & (deg==d))
        if not len(rows):
            continue
        degree_hist[d] = len(rows)
        A = [h[rows,cols] for h in coeff[:d+1]]
        # K = sum B_j x^j (1-x)^(d-j), at its actual degree d.
        B = [sum(comb(d-i,j-i)*A[i] for i in range(j+1)) for j in range(d+1)]
        neg = np.zeros(len(rows),dtype=bool)
        for j,V in enumerate(B):
            neg |= V<0
            k = V.argmax()
            if V[k]>best[0]:
                best = (V[k],(outer[cols[k]],S[rows[k]],d,j))
        for k in np.flatnonzero(neg):
            h = tuple(a[k] for a in A)
            if h in mixed:
                mixed[h][0] += 1
            else:
                mixed[h] = [1,outer[cols[k]],S[rows[k]]]
        if w==9 and d==16:
            i = S.index((5,3,1))
            j = S.index((8,7,6,5,3,1))
            k, = np.flatnonzero((rows==i) & (cols==j))
            check = [(j,b[k]) for j,b in enumerate(B) if b[k]]
            assert check==[(5,1),(6,9),(7,36),(8,192),(9,16),(10,2)]
    print("width",w,"tested",sum(degree_hist.values()),"skipped",ignored,
          "degrees",sorted(degree_hist.items()),"mixed",sum(z[0] for z in mixed.values()),
          "distinct mixed",len(mixed),"largest B",best,"seconds",round(monotonic()-start,1),
          flush=True)
    touching = 0
    for h,(count,lam,mu) in mixed.items():
        roots,t = certify_mixed(h)
        if roots:
            touching += count
        if t is not None:
            a,b = t.as_integer_ratio()
            k = 1
            while moment(h,k*a,k*(b-a))>=0:
                k *= 2
            p,r = k*a,k*(b-a)
            print("NEGATIVE",lam,mu,"h",h,"roots",roots,"t",t,
                  "K(t)",sum(v*t**i for i,v in enumerate(h)),
                  "p,r",p,r,"L/Beta",moment(h,p,r),flush=True)
            return False
    if mixed:
        print("mixed certified nonnegative; kernels with interior zeros:",touching,flush=True)
    return True

for w in range(1,11):
    if not test_width(w):
        break
```
