```python
from collections import Counter, defaultdict
from functools import cache
from itertools import accumulate, product
from math import comb
import numpy as np

def dominates(p, w):
    return sum(p) == sum(w) and all(
        sum(p[:i]) >= sum(w[:i]) for i in range(1, len(w) + 1)
    )

def numerator(lam, mu):
    n = sum(lam)
    Q = sum(comb(x, 2) for x in lam)
    # P-monomial branching ratios are bounded at t=infinity and at q=infinity
    # separately. The integral prefactor contributes (Q, n+n(lam)).
    # A transfer from alpha to mu in Delta adds at most n(mu)-n(alpha)
    # to the t-degree, and n(alpha)>=n(lam) for a contributing monomial.
    B = n + sum(i*x for i, x in enumerate(mu)) + 1
    N = (Q+1)*B
    unit = np.zeros(N, dtype=object)
    unit[0] = 1

    # Equation (4.2) and Hall duality: F=[z^mu] Delta_t(z) J_lam(z).
    # Group the six root transfers by sorted source monomial.
    kernel = defaultdict(Counter)
    roots = [(i,j) for i in range(4) for j in range(i+1,4)]
    def flow(idx, room, alpha, shift, used):
        if idx == len(roots):
            if min(alpha) < 0:
                return
            w = tuple(sorted((x for x in alpha if x), reverse=True))
            if dominates(lam, w):
                for h in range(used+1):
                    kernel[w][shift+h] += (-1)**(used-h)*comb(used,h)
            return
        i,j = roots[idx]
        for h in range(min(room[i:j])+1):
            v, a = room.copy(), alpha.copy()
            for u in range(i,j):
                v[u] -= h
            a[i] += h
            a[j] -= h
            flow(idx+1, v, a, shift+max(0,h-1), used+int(h>0))
    flow(0, [sum(lam[:i])-sum(mu[:i]) for i in (1,2,3)], list(mu), 0, 0)

    @cache
    def strip(p, v):
        # psi_{p/v} = product_{R minus C} b_v(s)/b_p(s).
        ex = Counter()
        for i, old in enumerate(v):
            if old == p[i]:
                continue
            for c in range(1,old+1):
                hv = sum(x >= c for x in v)
                if hv != sum(x >= c for x in p):
                    continue
                leg = hv-i-1
                for arm,sgn in ((old-c,1), (p[i]-c,-1)):
                    ex[B*arm+leg+1] += sgn
                    ex[B*(arm+1)+leg] -= sgn
        return tuple((e,h) for e,h in ex.items() if h)

    @cache
    def mono(p,w):
        if p == w:
            return unit
        assert dominates(p,w) and len(w) >= 2
        ans = np.zeros(N, dtype=object)
        size = sum(w[:-1])
        for z in product(*(range(lo,hi+1) for hi,lo in zip(p,p[1:]+(0,)))):
            if sum(z) != size:
                continue
            v = tuple(x for x in z if x)
            if not dominates(v,w[:-1]):
                continue
            term = mono(v,w[:-1]).copy()
            for e,h in strip(p,v):
                for _ in range(max(h,0)):
                    term[e:] -= term[:-e]
                for _ in range(max(-h,0)):
                    # (1-X^e)^-1 = product_j (1+X^(2^j e)).
                    j = e
                    while j < N:
                        term[j:] += term[:-j]
                        j *= 2
            ans += term
        return ans

    packed = np.zeros(N, dtype=object)
    for w, row in kernel.items():
        if not any(row.values()):
            continue
        term = mono(lam,w)
        for e,h in row.items():
            if h and e:
                packed[e:] += h*term[:-e]
            elif h:
                packed += h*term
    for i,x in enumerate(lam):
        for c in range(1,x+1):
            e = B*(x-c) + sum(y >= c for y in lam[i+1:]) + 1
            packed[e:] -= packed[:-e]
    mono.cache_clear()
    strip.cache_clear()
    return [(u//B,u%B,int(h)) for u,h in enumerate(packed) if h]

def newton(v):
    while v:
        yield v[0]
        v = [b-a for a,b in zip(v,v[1:])]

def experiment(m):
    lam,mu = (m+3,m+1,m), (m+1,m,m-1,4)
    n = sum(lam)
    F = numerator(lam,mu)
    Q = max(a for a,b,h in F)
    D = max(b for a,b,h in F)
    L = max(0,D-n)
    print("m,lambda,mu,n,minq,Q,degt,L,terms:",
          m,lam,mu,n,min(a for a,b,h in F),Q,D,L,len(F),flush=True)

    @cache
    def quotient(k):
        v = [0]*(Q*k+D+1)
        for a,b,h in F:
            v[a*k+b] += h
        for _ in range(n):
            v = list(accumulate(v))
            assert v.pop() == 0, ("inexact division",m,k)
        return v

    def A(k,d):
        v = quotient(k)
        return v[d] if 0 <= d < len(v) else 0

    pos = zeros = gaps = 0
    endpoints = set()
    for k in range(1,L+1):
        v = quotient(k)
        if min(v) < 0:
            d = next(d for d,h in enumerate(v) if h<0)
            print("WITNESS TO RECHECK",lam,mu,k,d,v[d],flush=True)
            return
        lo = next(i for i,h in enumerate(v) if h)
        hi = max(i for i,h in enumerate(v) if h)
        pos += len(v)-v.count(0)
        zeros += v.count(0)
        gaps += v[lo:hi+1].count(0)
        endpoints.add((lo-4*k,hi-Q*k,v[lo],v[hi]))
        if k in (1,L):
            d = (lo+hi)//2
            print("direct k,lo,hi,d,A:",k,lo,hi,d,v[d],flush=True)
    print("direct positive,zero,gaps; (lo-4k,hi-Qk,edge coeffs):",
          pos,zeros,gaps,sorted(endpoints),flush=True)

    # In a chamber the ordinary binomial layers have total degree <= n-1.
    # A finite layer is supported at 0 <= d-ak <= L. For k>L only
    # a=i can contribute such a layer, and only on a fixed-s line.
    bad = []
    counts = Counter()
    def record(kind,v,index,order):
        counts[kind] += 1
        counts[kind+"_zero"] += int(v==0)
        if v < 0:
            counts[kind+"_negative"] += 1
            if len(bad)<5:
                bad.append((kind,index,order,v))
    for i in range(Q):
        for s in range(L+1):
            vals = [A(k,i*k+s) for k in range(L+1,L+n+2)]
            for j,h in enumerate(newton(vals)):
                if j == n:
                    assert h==0, ("line degree",m,i,s,h)
                else:
                    record("line",h,(i,s),j)
        # s=L+1+x, k=s+1+y, x,y>=0. A triangular sample suffices.
        grid = [[A(L+2+x+y, i*(L+2+x+y)+L+1+x)
                 for y in range(n+1-x)] for x in range(n+1)]
        for p in range(n+1):
            for j,h in enumerate(newton(grid[0])):
                if p+j == n:
                    assert h==0, ("mixed degree",m,i,p,j,h)
                else:
                    record("mixed",h,i,(p,j))
            grid = [[b-a for a,b in zip(u,v)] for u,v in zip(grid,grid[1:])]

    # On d=Qk+s the ordinary part has total degree <= n-1. At s>L
    # there is no finite correction, so an n-by-n zero grid kills it
    # identically, including for s<=L. The latter offsets retain only
    # the k-independent finite correction from a=Q.
    assert all(A(k,Q*k+s)==0 for k in range(L+1,L+n+1)
               for s in range(L+1,L+n+1))
    edge = [A(L+1,Q*(L+1)+s) for s in range(L+1)]
    assert all(A(k,Q*k+s)==edge[s] for k in range(L+1,L+n+1)
               for s in range(L+1))
    for s,h in enumerate(edge):
        record("exterior",h,s,0)
    print("Newton counts:",dict(counts),"first negative differences:",bad,
          "exterior min,max,last:",min(edge),max(edge),edge[-1],flush=True)
    if bad:
        for k in range(L+1,L+2*n+3):
            v = quotient(k)
            if min(v)<0:
                d = next(i for i,h in enumerate(v) if h<0)
                print("WITNESS TO RECHECK",lam,mu,k,d,v[d],flush=True)
                break
    if m==5:
        print("prior ray cross-check:",A(52,1378),flush=True)
        assert A(52,1378)==851604920281456742726666785114
    quotient.cache_clear()

for m in (7,6,5):
    experiment(m)
```
