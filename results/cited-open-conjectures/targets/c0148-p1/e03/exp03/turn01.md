```python
from itertools import combinations
from functools import lru_cache
from math import comb
from itertools import accumulate
import sympy as sp

q, t = sp.symbols("q t")

def numerator(n):
    # Reading order of mu': (1), (2,3), (4,...,n).
    mandatory = {(2, 3), (3, 4)} | set(combinations(range(4, n+1), 2))
    optional = [(1, 2, 1, 0), (2, 4, 2, 1), (3, 5, 1, 0)]
    R = n + comb(n-3, 2) + 1
    raw = [[0]*(R+2) for _ in range(5)]
    for mask in range(8):
        edges = mandatory | {(a,b) for i,(a,b,_,_) in enumerate(optional) if mask>>i & 1}
        pred = [0]*(n+1)
        for a,b in edges:
            pred[b] |= 1 << (a-1)
        full = (1<<n)-1

        # [s_(1^|S|)] X_{H[S]}: insert vertices in increasing order
        # in a column of (34), first or immediately after an earlier neighbor.
        @lru_cache(None)
        def product(lengths):
            if not lengths:
                return (1,)
            z = product(lengths[:-1])
            k = lengths[-1]
            ans, window = [], 0
            for i in range(len(z)+k-1):
                window += (z[i] if i<len(z) else 0) - (z[i-k] if i>=k else 0)
                ans.append(window)
            return tuple(ans)

        def column(S):
            return product(tuple(sorted(1+(S & pred[b]).bit_count()
                            for b in range(1,n+1) if S>>(b-1)&1 and S & pred[b])))

        # [s_(n-2,2)] omega X_H = [y^2-y^1] in the sense of a
        # coefficient difference on the alphabet 1+y (Jacobi-Trudi).
        g = [0]*(len(edges)+1)
        for k,sign in [(2,1),(1,-1)]:
            for small in combinations(range(1,n+1), k):
                S = sum(1<<(v-1) for v in small)
                L = full ^ S
                cross = sum((L & pred[v]).bit_count() for v in small)
                for i,x in enumerate(column(S)):
                    for j,y in enumerate(column(L)):
                        g[cross+i+j] += sign*x*y

        # Multiply the three optional-edge factors of (35).
        terms = [(0,0,1)]
        for i,(_,_,l,a) in enumerate(optional):
            included = (mask>>i)&1
            s = -1 if included else 1
            terms = [(Q+e,T+f,c*h) for Q,T,c in terms
                     for e,f,h in [(0,0,s),(l,a+1-included,-s)]]
        for Q,T,c in terms:
            for j,h in enumerate(g):
                raw[Q][T+j] += c*h

    # Remaining prefactor in (35) is t^(-1)(1-t)^(n-3).
    F = [[0]*(R+1) for _ in range(5)]
    for Q,z in enumerate(raw):
        assert z[0] == 0
        for j,h in enumerate(z[1:]):
            if h:
                for i in range(n-2):
                    F[Q][j+i] += (-1)**i * comb(n-3,i)*h
    return F

def specialize(F,n,d):
    R = len(F[0])-1
    z = [0]*(4+d*R+1)
    for Q,row in enumerate(F):
        for j,h in enumerate(row):
            z[4-Q+d*j] += h
    for _ in range(n):
        z = list(accumulate(z))
    assert z[-n:] == [0]*n
    z = z[:-n]
    assert z == z[::-1]
    return z

for n in (6,7,8,9,10,11,12,14,16):
    F = numerator(n)
    R = len(F[0])-1
    P = [sp.Poly.from_dict({(j,):h for j,h in enumerate(row) if h},t,domain=sp.ZZ)
         for row in F]
    # Check the proposed bulk profile independently using the exact numerator.
    heights = list(range(1,n-2)) + [1,2,1]
    expected = sp.Poly(2,t)
    for h in heights:
        expected *= sp.Poly(1-t**h,t)
    assert sum(P,sp.Poly(0,t)) == expected
    common = sp.gcd_list(P)
    core = sum(q**i * p.exquo(common).as_expr() for i,p in enumerate(P))
    W = sum(abs(v) for row in F for v in row)
    ds = list(range(1,2*R+4)) + [3*R+7,5*R+1]
    zero, negative = [], []
    for d in ds:
        z = specialize(F,n,d)
        if not any(z): zero.append(d)
        if min(z)<0:
            m = next(i for i,v in enumerate(z) if v<0)
            negative.append((d,m,z[m]))
    print("N,R,W,first_tail_d =", n,R,W,
          max(n+3, W*(n-1)*(n+3)*R**(n-2)//2+1),
          "tests,max_d,zeros,negatives =",len(ds),max(ds),zero,negative,flush=True)
    if n in (6,7,8,12):
        print("common(t) =",sp.factor(common.as_expr()),
              "\nremaining(q,t) =",sp.factor(core),flush=True)
```
