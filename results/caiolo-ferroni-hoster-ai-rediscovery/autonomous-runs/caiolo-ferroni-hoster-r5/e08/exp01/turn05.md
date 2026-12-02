```python
from functools import cache, lru_cache
from itertools import combinations_with_replacement, groupby, product
from math import comb, prod
from collections import Counter
import time
import numpy as np

start = time.monotonic()
# A type records (threshold c, Newton order v) at n=c+1.
types = ((1,0),(1,1),(2,0),(2,1),(2,2))
c = (1,1,2,2,2)
v = (0,1,0,1,2)
K = 176
Q = 1 << K
# Every mixed difference has absolute coefficients bounded by
# 2^18 * 2^21 * 45^21 < Q/2, by the flag formula and ordered bases.
assert 2**39 * 45**21 < Q//2

@cache
def selections(s):
    if not s:
        return (((),(),1),)
    h = s.count(s[0])
    x = s[:1]
    return tuple((x*j+a,x*(h-j)+b,comb(h,j)*m)
                 for a,b,m in selections(s[h:]) for j in range(h+1))

@cache
def weight(s,closed):
    w = [1]
    for i in s:
        h = c[i]-closed
        if h<v[i]:
            return ()
        z = [0]*(len(w)+h)
        for j in range(v[i],h+1):
            C = comb(c[i]+1,j-v[i])
            for k,t in enumerate(w):
                z[k+j] += C*t
        w = z
    return tuple(w)

@cache
def partial(a,b,ca,cb):
    p,q = weight(a,ca),weight(b,cb)
    if not p or not q:
        return ()
    w = [0]*(len(p)+len(q)-1)
    for i,h in enumerate(p):
        if h:
            for j,k in enumerate(q):
                w[i+j] += h*k
    return tuple((j,k) for j,k in enumerate(w) if k)

# State (q,A,B). A empty: uniform base of rank q, or free if q=0.
# len(A)=q: A is the unique circuit-hyperplane. B is its complement.
@cache
def normalize(q,A,B):
    if A and (len(A)<q or not B):
        if len(A)==q and not B:
            q -= 1
        B = tuple(sorted(A+B))
        A = ()
    if not A and (q==0 or len(B)<=q):
        off = sum(c[i]+1 for i in B if v[i]==0)
        return (0,(),tuple(i for i in B if v[i])),off
    return (q,A,B),0

@cache
def rk(S):
    q,A,B = S
    return sum(c[i] for i in A+B)+(q if q else len(B))

@lru_cache(maxsize=384)
def rows(S):
    q,A,B = S
    cnt = Counter()
    for a,da,ma in selections(A):
        for b,db,mb in selections(B):
            if not (da or db):
                continue
            l = len(a)+len(b)
            if q:
                s = min(q,l)-int(bool(A) and a==A and not b)
                ca = int(min(q,l+1)-int(bool(A) and len(a)==q-1 and not b)==s)
                cb = int(min(q,l+1)==s)
            else:
                ca = cb = 0
            w = partial(da,db,ca,cb)
            if not w:
                continue
            T,off = normalize(q,a,b)
            for t,h in w:
                cnt[T,t+off] += ma*mb*h
    return tuple((T,k,rk(S)-rk(T)-k,h) for (T,k),h in cnt.items())

@cache
def properterms(S,j):
    # Derivative in each omitted page acts only on its flat multiplicity;
    # derivatives in each retained page act only on the lower polynomial.
    V = [0]*(rk(S)+1)
    for T,k,d,h in rows(S):
        assert d>0
        V[d] += h*fh(T,k+j)[0]
    T = U = 0
    for d,w in enumerate(V):
        if w:
            w = -w if d&1 else w
            T += w
            U += w << (K*d)
    return T,U

@cache
def fh(S,k):
    if rk(S)+k==0:
        return 1,1
    T = U = 0
    for j in range(k+1):
        a,b = properterms(S,j)
        if j<k:
            f = fh(S,j)[0]
            a += f
            b += f
        m = comb(k,j)*(-1 if (k-j)&1 else 1)
        T += m*a
        U += (m*b) << (K*(k-j))
    h,rem = divmod(T-U,Q-1)
    assert not rem
    return h-U,h

@cache
def component(q,A,B):
    S,k = normalize(q,A,B)
    r = rk(S)+k
    h = fh(S,k)[1]
    H = []
    for _ in range(r):
        z = h % Q
        if z>Q//2:
            z -= Q
        H.append(z)
        h = (h-z)//Q
    assert h==0 and H==H[::-1]
    g = []
    for j in range((r-1)//2+1):
        g.append(H[j]-sum(w*comb(r-1-2*i,j-i) for i,w in enumerate(g)))
    return tuple(g)

def uniform(q,A,B):
    return component(q,(),tuple(sorted(A+B)))
def sparse(q,colors,caps):
    U = uniform(q,(),colors)
    g = [(1-len(caps))*x for x in U]
    for C in caps:
        a = tuple(sorted(colors[i] for i in C))
        b = tuple(sorted(colors[i] for i in range(len(colors)) if i not in C))
        Z = component(q,a,b)
        for i,z in enumerate(Z):
            g[i] += z
    return tuple(g)

legs = ((0,1),(2,3),(4,5),(6,7))
VC = tuple(legs[i]+legs[j] for i in range(4) for j in range(i) if (i,j)!=(3,2))
PC = ((0,1,2),(3,4,5),(0,4,6),(3,1,6),(0,5,7),(3,2,7),(1,5,8),(4,2,8))
assert sparse(4,(0,)*8,VC)==(689,1968740,163204722,2073686702,5464665910,2374710310)
assert sparse(4,(2,)*4+(0,)*4,VC)==(1776,86143929,42271498763,2633134411730,39447936572915,172132876433694,211031468531502,50810078730310)

def evalsign(g,a,b):
    # Sign of G(-a/b), exactly.
    n = len(g)-1
    z = g[-1]
    B = 1
    for j in range(n-1,-1,-1):
        B *= b
        z = B*g[j]-a*z
    return (z>0)-(z<0)

def all_multi(n):
    return combinations_with_replacement(range(5),n)

# For fixed c,v, a chain of full-page masks can be affected by at most
# one circuit-hyperplane C: it must meet C or a (q-1)-subset of C.
# Thus every flag count, and hence gamma, is U+sum_C(K_C-U).
# Test whether even the extremes h*K_C-(h-1)*U share separators.
for q,N,h in ((4,8,5),(3,9,8)):
    spectra = {}
    for p in range(N+1):
        colors = (0,)*(N-p)+(2,)*p
        r = 12+p
        anchor = uniform(q,(),colors)
        roots = np.roots([float(x) for x in anchor[::-1]])
        assert max(abs(roots.imag))<1e-8
        mag = sorted(-rr.real for rr in roots)
        grid = []
        for lo,hi in zip(mag,mag[1:]):
            options = []
            for e in range(-38,9):
                for j in range(16,32):
                    a,b = (j<<max(0,e)),(16<<max(0,-e))
                    if lo<a/b<hi:
                        options.append((a,b))
            grid.append(options)
        spectra[r] = [grid,0,0,0]
    for A in all_multi(q):
        for B in all_multi(N-q):
            r = 12+sum(c[i]-1 for i in A+B)
            grid,tested,badend,zero = spectra[r]
            U = uniform(q,A,B)
            Z = component(q,A,B)
            E = tuple(h*z-(h-1)*u for u,z in zip(U,Z))
            if not any(E):
                zero += 1
            else:
                badend += int(E[0]<0 or E[-1]<0)
                for j,opts in enumerate(grid):
                    sg = -1 if j%2==0 else 1
                    grid[j] = [(a,b) for a,b in opts if sg*evalsign(E,a,b)>=0]
            spectra[r] = [grid,tested+1,badend,zero]
    print("base",q,N,"elapsed",round(time.monotonic()-start,2),flush=True)
    for r,(grid,tested,badend,zero) in sorted(spectra.items()):
        best = [min(opts,key=lambda ab:(ab[0]/__import__('math').gcd(*ab)+ab[1]/__import__('math').gcd(*ab)))
                if opts else None for opts in grid]
        from fractions import Fraction
        print("r",r,"extreme-types",tested,"negative endpoint",badend,"identically zero",zero,
              "joint weak cuts",[str(Fraction(*t)) if t else None for t in best],flush=True)
    print("component cache",component.cache_info(),"lower states",fh.cache_info().currsize,flush=True)
```
