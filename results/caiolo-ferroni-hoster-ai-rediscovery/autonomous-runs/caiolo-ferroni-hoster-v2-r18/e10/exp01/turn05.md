```python
from collections import Counter
from functools import cache
from fractions import Fraction
from math import comb, factorial
from time import monotonic
import numpy as np
import sympy as sp

# Extend the same test to ALL q=2^k, with d,s and truncations as before.
# For fixed s,d,overlap, every gamma coefficient is polynomial in q
# once the six or fewer marked directions fit with a direction left over.
# Gaussian containment proves polynomiality. Its degree is <= binom(d,2):
# each rank-selected flag projects to three weak flags, with only finitely
# many rank patterns and spike flags, and at most O(q^binom(d,2)) core
# flags. This also bounds their signed sums in Theorem 4.9.

Z, L = -1, -2
def dim(t):
    return 0 if t == Z else 2 if t == L else 1

@cache
def spike(s):
    e = [1 << i for i in range(s)]
    cols = e + [v ^ ((1<<s)-1) for v in e]
    spaces = [frozenset([0])]
    seen = set(spaces)
    for W in spaces:
        for c in cols:
            if c not in W:
                U = W.union(w ^ c for w in W)
                if U not in seen:
                    seen.add(U)
                    spaces.append(U)
    keys, records, types, z = {}, [], [], []
    for W in sorted(spaces, key=len):
        m = sum(1<<j for j,c in enumerate(cols) if c in W)
        line = (3,6,5)
        ins = [j for j,v in enumerate(line) if v in W]
        u = Z if not ins else ins[0] if len(ins)==1 else L
        bad = tuple(j for j,v in enumerate(line)
                    if any(c not in W and (c^v) in W for c in cols))
        hist = Counter(t for n,t in records if n&m == n)
        k = (len(W).bit_length()-1,u,bad,tuple(sorted(hist.items())))
        if k not in keys:
            i = keys[k] = len(types)
            types.append(k[:3])
            z.append(tuple(hist.items()))
        records.append((m,keys[k]))
    return types,z

@cache
def structure(s,o):
    types,z = spike(s)
    marked = 6-o
    core = [(0,Z)] + [(b,u) for b in range(1,5)
                        for u in [Z]+list(range(marked+1))+[L]]
    blocks = [[(r-dim(t),lab[t] if t>=0 else t,
                frozenset(lab[i] for i in bad)) for r,t,bad in types]
              for lab in (tuple(range(3)),tuple(range(o))+tuple(range(3,marked)))]
    ranks = np.full((len(core),len(types),len(types)),-1,dtype=np.int8)
    for j,(p,v,B) in enumerate(blocks[0]):
        for k,(a,w,C) in enumerate(blocks[1]):
            for i,(b,u) in enumerate(core):
                dirs = {u,v,w}-{Z}
                T = Z if not dirs else next(iter(dirs)) if len(dirs)==1 else L
                if b and T!=u: continue
                if (T==L and (B or C)) or T in B or T in C: continue
                ranks[i,j,k] = b+p+a+dim(T)
    tops = {b+2:(i,len(types)-1,len(types)-1)
            for i,(b,u) in enumerate(core) if u==L}
    return core,z,ranks,tops

@cache
def gauss(n,k,q):
    if k==0 or k==n: return 1
    return gauss(n-1,k-1,q)+q**k*gauss(n-1,k,q)

def transform(x,rows,axis):
    a = x.swapaxes(axis,0)
    y = a.copy()
    for j,row in enumerate(rows):
        out = y[j]
        for i,n in row:
            if n==1: out += a[i]
            else: out += a[i]*n
    return y.swapaxes(axis,0)

def grid(s,q,o):
    core,z,ranks,tops = structure(s,o)
    marked = 6-o
    assert q+1>marked
    zc = []
    for j,(b,u) in enumerate(core):
        row = []
        for i,(a,v) in enumerate(core[:j]):
            if a>b or not (v==Z or u==L or u==v): continue
            n = q+1-marked if u==L and v==marked else 1
            row.append((i,n*gauss(b,a,q)*q**(a*(dim(u)-dim(v)))))
        zc.append(row)
    R = 6+2*(s-2)
    Q = 1 << (q-1).bit_length()
    n0 = (Q**6-1)//(Q-1)-(Q+1)
    # Formal nonfield samples: bound ABSOLUTE gamma coefficients by 4^R
    # times the maximal-flag bound at the next power of two. Flag counts
    # are monotone between these samples (all containment weights are).
    bound = 4**R*factorial(R)*sum(comb(n0,j)*comb(4*s,R-j) for j in range(7))
    bits = bound.bit_length()+2
    base = 1<<bits
    prev = np.zeros(ranks.shape,dtype=object)
    cur = np.ones(ranks.shape,dtype=object)
    res = {}
    for k in range(1,R+1):
        for d,I in tops.items():
            if 6<=k<=ranks[I]:
                val = cur[I]
                g = []
                for i in range((k-1)//2+1):
                    a = (val+base//2)%base-base//2
                    assert abs(a)<=bound
                    g.append(a)
                    val = (val-a)>>bits
                assert val==0
                res[d,k] = tuple(g)
        if k==R: break
        aug = cur+(prev<<bits)
        a = np.where(ranks==k,aug,0)
        for ax,rows in ((2,z),(1,z),(0,zc)):
            a = transform(a,rows,ax)
        prev,cur = cur,np.where(ranks>k,a-aug,0)
    return res

def differences(v):
    c = []
    while v:
        c.append(v[0])
        v = [b-a for a,b in zip(v,v[1:])]
    while c and c[-1]==0: c.pop()
    return c

def ev(c,n):
    return sum(comb(n,j)*v for j,v in enumerate(c) if j<=n)

def bezdet(g):
    m = len(g)-1
    h = [(j+1)*g[j+1] for j in range(m)]+[0]
    B = [[0]*m for j in range(m)]
    for i in range(1,m+1):
        for j in range(i):
            v = g[i]*h[j]-g[j]*h[i]
            for k in range(i-j):
                B[i-1-k][j+k] += v
    # det Bez(G,G') = lc(G)^2 disc(G), without division by lc(G).
    prev,sign = 1,1
    for j in range(m-1):
        if not B[j][j]:
            k = next((k for k in range(j+1,m) if B[k][j]),None)
            if k is None: return 0
            B[j],B[k] = B[k],B[j]
            sign = -sign
        pivot = B[j][j]
        for i in range(j+1,m):
            for k in range(j+1,m):
                B[i][k] = (pivot*B[i][k]-B[i][j]*B[j][k])//prev
        prev = pivot
    return sign*B[-1][-1]

def nonvanishing_tail(c):
    # Newton coefficients at q=8. After shifting to a point where their
    # signs agree, the polynomial cannot vanish on the REAL half-line
    # q >= shifted origin + degree, not merely on the integer samples.
    assert c
    n = len(c)-1
    if c[-1]<0: c = [-a for a in c]
    shift = 0
    while True:
        coeff = c if shift==0 else [
            sum(comb(shift,k-j)*c[k] for k in range(j,min(n,j+shift)+1))
            for j in range(n+1)]
        if coeff[0]>0 and min(coeff)>=0: return 8+shift+n
        shift = 8 if not shift else 2*shift

t = sp.Symbol("t")
def sturm(g):
    P = sp.Poly.from_list(list(reversed(g)),t,domain=sp.QQ)
    seq = P.sturm()
    def V(u):
        a = [v for v in u if v]
        return sum(i!=j for i,j in zip(a,a[1:]))
    return (P.gcd(P.diff()).degree(),
            V([(-1)**h.degree()*sp.sign(h.LC()) for h in seq]),
            V([sp.sign(h.eval(0)) for h in seq]))

def certify(s,o):
    samples = [grid(s,q,o) for q in range(6,23)]
    counts = Counter()
    maxtail = 0
    minlim = None
    mindegree, maxdegree = 1000,0
    for d,r in samples[0]:
        D = comb(d,2)
        cols = list(zip(*(z[d,r] for z in samples)))
        cs = [differences(list(v)) for v in cols]
        assert all(len(c)<=D+1 for c in cs)
        def gamma(q):
            return tuple(ev(c,q-6) for c in cs)
        assert all(gamma(q)==samples[q-6][d,r] for q in range(6,23))
        m = len(cs)-1
        N = 2*m*D
        vals = [gamma(q) for q in range(8,8+N+2)]
        det = differences([bezdet(g) for g in vals])
        assert len(det)<=N+1
        end = [differences([g[j] for g in vals[:D+2]]) for j in (0,-1)]
        bound = max(nonvanishing_tail(c) for c in [det]+end)
        mindegree,maxdegree = min(mindegree,len(det)-1),max(maxdegree,len(det)-1)
        maxtail = max(maxtail,bound)
        # Discriminant SIGN is not the root test. Certify the full Sturm
        # count at every field below the tail AND at a field on the tail;
        # no root can collide, cross 0, or escape to infinity thereafter.
        q = 8
        while True:
            g = gamma(q)
            cert = sturm(g)
            counts[cert] += 1
            if cert!=(0,m,0):
                print("RECHECK",s,o,d,r,q,g,cert,flush=True)
            if q>=bound: break
            q *= 2
        if r==6:
            def lc(c): return Fraction(c[-1],factorial(len(c)-1))
            a,b,c = cs
            e = len(a)+len(c)-2*len(b)
            assert e<=0
            lim = 1-4*lc(a)*lc(c)/lc(b)**2 if e==0 else Fraction(1)
            v = (lim,d)
            if minlim is None or v<minlim: minlim=v
    return len(samples[0]),maxtail,(mindegree,maxdegree),counts,minlim

start = monotonic()
total = 0
allcert = Counter()
for s in (4,5,6):
    for o in range(4):
        n,Q,degs,counts,lim = certify(s,o)
        total += n
        allcert.update(counts)
        print("ALL-FIELD s,overlap",s,o,"(d,r) families",n,
              "max real-tail threshold",Q,"Bezout-det degrees",degs,
              "Sturm",dict(counts),"min limiting rank-six D/B^2 & d",lim,
              "seconds",round(monotonic()-start,1),flush=True)
print("TOTAL q>=8 families",total,"finite Sturm checks",sorted(allcert.items()))
```
