```python
from math import comb, factorial, prod
from functools import cache
from itertools import combinations
from collections import Counter
import sympy as sp
import time

z = sp.Symbol("z")

def partitions(n, least=1):
    if n == 0:
        yield ()
    for a in range(least, n + 1):
        for rest in partitions(n-a, a):
            yield (a,) + rest

def separators(r):
    h = r-2
    A, B = [1], [1]+[0]*h
    for m in range(1, h+1):
        old = A
        A = [(k+1)*(old[k] if k < len(old) else 0)
             + (m-k)*(old[k-1] if k else 0) for k in range(m)]
        for k, v in enumerate(A):
            B[k+1] += comb(h,m)*v
    G = []
    for k in range(h//2+1):
        v = B[k]
        G.append(v)
        for i in range(h-2*k+1):
            B[k+i] -= v*comb(h-2*k,i)
    assert not any(B)
    S = sp.Poly(sum(v*(-z)**k for k,v in enumerate(G)), z)
    roots = S.intervals(eps=sp.Rational(1,2**80))
    assert len(roots) == S.degree() and all(a > 0 and m == 1 for (a,b),m in roots)
    return S, [ab for ab,m in roots[:(r-1)//2-1]]

def run(r):
    s, n, d = r-1, r+1, (r-1)//2
    width = ((n+1)*factorial(n)**2).bit_length()+1
    mask = (1 << width)-1
    S, isol = separators(r)
    den = 1 << 76
    rows = []
    for j,(a,b) in enumerate(isol,1):
        l, u = int(sp.floor(a*den)), int(sp.ceiling(b*den))
        def row(lower):
            return tuple((-1)**(j+k)*den**(d-k)*
                         (l if ((j+k)%2 == 0) == lower else u)**k
                         for k in range(d+1))
        rows.append((row(True),row(False)))

    @cache
    def state(blocks):
        k = blocks[-1]
        h = sum(blocks)-k
        if h == 0:
            return (factorial(k),)+(0,)*(k-1), (0,)*k
        D, A = state(blocks[:-1])
        suffix = sum(D)+sum(A)
        prefix = 0
        newD, newA = [], []
        for q in range(1,h+2):
            ways = comb(h+k-q,k-1)*factorial(k)
            newD.append(suffix*ways)
            newA.append((prefix*ways) << width)
            if q <= h:
                suffix -= D[q-1]+A[q-1]
                prefix += D[q-1]
        return tuple(newD+[0]*(k-1)), tuple(newA+[0]*(k-1))

    @cache
    def prefixes(blocks):
        D,A = state(blocks)
        exact = [v+w for v,w in zip(D,A)]
        tail, accum = sum(exact), 0
        out = []
        for v in exact:
            accum += tail
            out.append(accum)
            tail -= v
        return tuple(out)

    def decode(v):
        assert v >> ((d+1)*width) == 0
        return tuple((v >> (k*width)) & mask for k in range(d+1))

    def test(C,j):
        lo,hi = rows[j]
        if sum(v*w for v,w in zip(C,lo)) > 0:
            return 1
        if sum(v*w for v,w in zip(C,hi)) < 0:
            return -1
        a,b = isol[j]
        P = sp.Poly(sum(v*(-z)**k*(-1)**(j+1) for k,v in enumerate(C)),z)
        if a == b:
            return int(sp.sign(P.eval(a)))
        common = sp.gcd(P,S)
        if common.degree() and common.count_roots(a,b):
            return 0
        while P.count_roots(a,b):
            c = (a+b)/2
            if S.eval(c) == 0:
                return int(sp.sign(P.eval(c)))
            if S.eval(a)*S.eval(c)<0:
                b = c
            else:
                a = c
        return int(sp.sign(P.eval((a+b)/2)))

    F = [factorial(i) for i in range(n+1)]
    def fall(a,k):
        return F[a]//F[a-k]

    def chains(L,parts):
        counts = Counter()
        mult3 = sum(a*b*c for a,b,c in combinations(parts,3))
        for i in range(L+1):
            top = s-i-1
            base = [1]*s
            if mult3:
                base[top] = 3
                counts[tuple(base)] += fall(L,i)*mult3*F[n-i-3]
            base[top] = 2
            for a,f in Counter(parts).items():
                b = n-L-a
                if a < 2 or b < 2:
                    continue
                loops = L-i+a-2
                for j in range(loops+1):
                    bot = top-1-j
                    assert bot >= 0
                    base[bot] = 2
                    counts[tuple(base)] += (fall(L,i)*f*comb(a,2)*fall(loops,j)
                                             *comb(b,2)*F[n-i-j-4])
                    base[bot] = 1
        return counts

    types = mixed = checked = failed = 0
    leads = []
    for L in range(n-1):
        for parts in partitions(n-L):
            # A coloop of Q is a loop of N; deleting it reduces the excess.
            if len(parts)<2 or (len(parts)==2 and parts[0]==1):
                continue
            types += 1
            by = chains(L,parts)
            assert by and sum(by.values()) <= F[n]
            mixed += int(any(3 in b for b in by) and any(2 in b for b in by))
            v = [0]*n
            for b,c in by.items():
                for u,p in enumerate(prefixes(b)):
                    v[u] += c*p
            for u,p in enumerate(v):
                C = decode(p)
                assert C[0] > 0 and C[-1] > 0
                for j in range(len(rows)):
                    sg = test(C,j)
                    checked += 1
                    if sg <= 0:
                        failed += 1
                        if len(leads)<4:
                            leads.append((L,parts,u,j+1,sg,C))
            if r==5 and L==0 and parts==(2,2,2):
                print("rank-5 mixed example: shape counts",sorted(by.items()),
                      "prefix coefficients",[decode(p) for p in v],flush=True)

    # The individual shapes need not come from any matroid; distinguish those misses.
    shape_bad = []
    for b in [tuple(3 if i==a else 1 for i in range(s)) for a in range(s)] + [
            tuple(2 if i in (a,c) else 1 for i in range(s)) for a,c in combinations(range(s),2)]:
        for u,p in enumerate(prefixes(b)):
            C = decode(p)
            for j in range(len(rows)):
                sg = test(C,j)
                if sg <= 0:
                    shape_bad.append((b,u,j+1,sg))
    state.cache_clear()
    prefixes.cache_clear()
    print("r,types,mixed,prefixes,sign_checks,failed,raw_shape_misses:",
          r,types,mixed,types*n,checked,failed,len(shape_bad),
          "first_raw_miss",shape_bad[:1],"type_leads",leads,flush=True)
    return bool(failed)

start = time.monotonic()
for r in range(5,19):
    if run(r) or time.monotonic()-start > 150:
        break
```
