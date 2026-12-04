```python
from collections import Counter, defaultdict
from functools import cache
from itertools import product
import numpy as np

def triangular_check(lam, k, queries):
    # Independent of the two-letter kernel: compute monomial coordinates of
    # monic P_lam(t^k,t), then subtract Hall-Littlewood P rows.
    D = max(d for mu, degrees in queries.items() for d in degrees)
    one = np.array([1], dtype=object)
    zero = np.array([], dtype=object)

    def trim(x):
        j = len(x)
        while j and not x[j-1]:
            j -= 1
        return x[:j].copy()

    def apply(x, factors):
        if not len(x):
            return zero
        top = D if any(c < 0 for e,c in factors) else min(
            D, len(x)-1 + sum(e*c for e,c in factors))
        y = np.zeros(top+1, dtype=object)
        y[:len(x)] = x
        for e,c in factors:
            if e > top:
                continue
            assert e > 0
            for _ in range(max(0,c)):
                y[e:] = y[e:] - y[:-e]
            for _ in range(max(0,-c)):
                h = e
                while h <= top:
                    y[h:] = y[h:] + y[:-h]
                    h *= 2
        return trim(y)

    @cache
    def dominates(A,B):
        v = 0
        for i,b in enumerate(B):
            v += (A[i] if i < len(A) else 0) - b
            if v < 0:
                return False
        return True

    @cache
    def strips(A):
        out = defaultdict(list)
        for parts in product(*(range(y,x+1) for x,y in zip(A,A[1:]+(0,)))):
            B = tuple(v for v in parts if v)
            out[sum(A)-sum(B)].append(B)
        return out

    @cache
    def conjugate(A):
        return tuple(sum(y >= j for y in A) for j in range(1,A[0]+1)) if A else ()

    @cache
    def psi(A,B,mac):
        z = Counter()
        if not mac:
            old, new = Counter(B), Counter(A)
            for j,c in old.items():
                if c > new[j]:
                    z[c] += 1
        else:
            ca,cb = conjugate(A),conjugate(B)
            for i,b in enumerate(B):
                if A[i] == b:
                    continue
                for j in range(1,b+1):
                    if ca[j-1] != cb[j-1]:
                        continue
                    l = cb[j-1]-i-1
                    for a,sign in ((b-j,1),(A[i]-j,-1)):
                        z[k*a+l+1] += sign
                        z[k*(a+1)+l] -= sign
        return tuple((e,c) for e,c in z.items() if c)

    @cache
    def monomial(A,rho,mac):
        if A == rho:
            return one
        if not dominates(A,rho):
            return zero
        y = np.zeros(D+1,dtype=object)
        for B in strips(A).get(rho[0],()):
            a = monomial(B,rho[1:],mac)
            if len(a):
                a = apply(a,psi(A,B,mac))
                y[:len(a)] += a
        return trim(y)

    def parts(n,bound):
        if not n:
            yield ()
        else:
            for a in range(min(n,bound),0,-1):
                for B in parts(n-a,a):
                    yield (a,)+B

    hooks = Counter({1:-sum(lam)})
    for i,x in enumerate(lam):
        for j in range(1,x+1):
            hooks[k*(x-j)+conjugate(lam)[j-1]-i] += 1
    hooks = tuple((e,c) for e,c in hooks.items() if c)

    solved = []
    for rho in parts(sum(lam),lam[0]):
        if not dominates(lam,rho) or not any(dominates(rho,mu) for mu in queries):
            continue
        y = np.zeros(D+1,dtype=object)
        a = monomial(lam,rho,True)
        y[:len(a)] = a
        for eta,z in solved:
            if not dominates(eta,rho):
                continue
            h = monomial(eta,rho,False)
            if len(h):
                a = np.convolve(z,h)[:D+1]
                y[:len(a)] -= a
        y = trim(y)
        if len(y):
            solved.append((rho,y))
        if rho in queries:
            a = apply(y,hooks)
            ans = {d:int(a[d]) if d<len(a) else 0 for d in queries[rho]}
            print("HL TRIANGULAR",lam,rho,k,ans,flush=True)
            for d,expected in queries[rho].items():
                if expected is not None:
                    assert ans[d] == expected, (lam,rho,k,d,ans[d],expected)

triangular_check((6,6,4),2,{(5,4)+(1,)*7:{22:105,23:None,24:None,25:None}})
A = (6,5,4,3,2,1)
mu = (3,3)+(1,)*15
triangular_check(A,2,{(4,2)+(1,)*15:{42:6156,43:None},mu:{42:7294,43:None}})
triangular_check(A,5,{mu:{105:9619366,106:24061814,107:56968240,
                           108:128436908,109:277133924}})
```
