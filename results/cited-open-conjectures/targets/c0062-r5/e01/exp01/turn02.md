```python
from collections import Counter
from itertools import accumulate
from math import comb, prod
from sympy import ZZ
from sympy.polys.rings import ring
from sympy.utilities.iterables import multiset_permutations

R, q, t = ring("q,t", ZZ)

def parts(n, cap):
    if not n:
        yield ()
    for i in range(min(n, cap), 0, -1):
        for s in parts(n-i, i):
            yield (i,) + s

def dom(lam, mu):
    return all(sum(lam[:i]) >= sum(mu[:i]) for i in range(1, len(mu)+1))

def kostka(shape, mu):
    if not dom(shape, mu):
        return R.zero, 0
    cells = [(r,c) for r,L in enumerate(shape) for c in range(L)]
    ix = {x:i for i,x in enumerate(cells)}
    left = [ix.get((r,c-1), -1) for r,c in cells]
    above = [ix.get((r-1,c), -1) for r,c in cells]
    read = [ix[r,c] for r,L in enumerate(shape) for c in reversed(range(L))]
    w, rem, tally = [0]*len(cells), list(mu), Counter()
    def fill(i):
        if i == len(w):
            z = [w[j] for j in read]
            ch = 0
            while z:
                pos, index, used = -1, 0, set()
                for a in range(max(z)+1):
                    h = next((h for h in range(pos+1,len(z)) if z[h] == a), None)
                    if h is None:
                        h = z.index(a)
                        index += 1
                    used.add(h)
                    ch += index
                    pos = h
                z = [a for h,a in enumerate(z) if h not in used]
            tally[ch] += 1
            return
        lo = max(w[left[i]] if left[i] >= 0 else 0,
                 w[above[i]]+1 if above[i] >= 0 else 0)
        for a in range(lo,len(rem)):
            if rem[a]:
                rem[a] -= 1
                w[i] = a
                fill(i+1)
                rem[a] += 1
    fill(0)
    return sum((v*t**b for b,v in tally.items()), R.zero), sum(tally.values())

def numerators(lam):
    n = sum(lam)
    shapes = list(parts(n,n))
    K, O = {}, {}
    for rho in shapes:
        for mu in shapes:
            K[rho,mu], O[rho,mu] = kostka(rho,mu)
    cells = [(r,c) for r in reversed(range(len(lam))) for c in range(lam[r])]
    ix = {x:i for i,x in enumerate(cells)}
    attacks = [(i,j) for i,(r,c) in enumerate(cells) for j,(s,d) in enumerate(cells)
               if i < j and (r == s or (r == s+1 and c > d))]
    vertical = [(i,ix[r-1,c],lam[r]-1-c,1+sum(L>c for L in lam[r+1:]))
                for i,(r,c) in enumerate(cells) if r]
    nl = sum(r*L for r,L in enumerate(lam))
    C, X = {}, {}
    for rho in shapes:
        H = Counter()
        for w in multiset_permutations([a for a,L in enumerate(rho) for _ in range(L)]):
            a, b = sum(w[i]>w[j] for i,j in attacks), nl
            for i,j,arm,leg1 in vertical:
                if w[i]>w[j]:
                    a -= arm
                    b -= leg1
            H[a,b] += 1
        M = sum((v*q**a*t**b for (a,b),v in H.items()), R.zero)
        C[rho] = M - sum((O[s,rho]*cs for s,cs in C.items() if O[s,rho]), R.zero)
        assert {e:v for e,v in C[rho].items() if e[0] == 0} == dict(K[rho,lam])
    for rho in reversed(shapes):
        X[rho] = C[rho] - sum((K[rho,s]*xs for s,xs in X.items() if K[rho,s]), R.zero)
    hook = prod((1-t**(L-c+sum(h>c for h in lam[r+1:]))
                 for r,L in enumerate(lam) for c in range(L)), start=R.one)
    for mu in shapes:
        A = X[mu]*prod((1-t**j for h in Counter(mu).values() for j in range(1,h+1)),
                       start=R.one)
        assert sum((v*t**(a+b) for (a,b),v in A.items()), R.zero) == hook*K[lam,mu]
        if mu != lam and dom(lam,mu):
            assert A
            yield mu, sorted((a,b,int(v)) for (a,b),v in A.items())

def newton(values):
    out = []
    while values:
        out.append(values[0])
        values = [b-a for a,b in zip(values,values[1:])]
    return out

# For k>D=max deg_t and d=j*k+s, 0<=s<k, the contributing q-degrees
# are a<j and those a=j with b<=s. Prove coefficientwise positivity on
# entire chambers by the exact Newton expansion in binomial polynomials.
for lam in [(3,2,1), (4,2,1), (4,3,1)]:
    n = sum(lam)
    stats, failures, negative_values = Counter(), [], []
    def inspect(values, tag):
        stats["Newton coefficients"] += len(values)
        stats["positive Newton coefficients"] += sum(x>0 for x in values)
        if min(values) < 0:
            failures.append((tag, values))
    for mu, T in numerators(lam):
        stats["pairs"] += 1
        D = max(b for a,b,v in T)
        m, M = min(a for a,b,v in T), max(a for a,b,v in T)
        # Fill the finite gap, so a successful chamber proof covers every k>=1.
        for k in range(1,D+1):
            p = [0]*(1+max(n,max(k*a+b for a,b,v in T)))
            for a,b,v in T:
                p[k*a+b] += v
            for _ in range(n):
                p = list(accumulate(p))
                assert p.pop() == 0
            stats["finite k quotients"] += 1
            if min(p) < 0:
                d = next(d for d,v in enumerate(p) if v<0)
                negative_values.append((mu,k,d,p[d],T))
        for j in range(m,M+1):
            available = [(j-a,b,v) for a,b,v in T if a<=j]
            def F(k,s):
                val = sum(v*comb(n-1+h*k+s-b,n-1)
                          for h,b,v in available if h or b<=s)
                if val < 0:
                    negative_values.append((mu,k,j*k+s,val,T))
                return val
            # Fixed s<D: F(D+1+x,s) has degree <=n-1 in x.
            for s in range(D):
                co = newton([F(D+1+x,s) for x in range(n)])
                inspect(co, (mu,j,"fixed s",s))
                stats["univariate chambers"] += 1
            # s>=D: write s=D+u, k=D+1+u+v, independently u,v>=0.
            # F is polynomial of total degree <=n-1, and its mixed
            # forward differences are the exact bivariate Newton coefficients.
            rows = [newton([F(D+1+u+v,D+u) for v in range(n)]) for u in range(n)]
            for h in range(n):
                co = newton([row[h] for row in rows])
                assert not any(co[n-h:])
                inspect(co, (mu,j,"quadrant",h))
                if j == M:
                    assert not any(co)  # all-terms polynomial identically zero: entire tail
            stats["bivariate chambers"] += 1
    print(lam,dict(stats),"uncertified Newton slices",len(failures),
          "negative evaluated values",len(negative_values),flush=True)
    if failures:
        print("first uncertified slices",failures[:4],flush=True)
    if negative_values:
        print("NEGATIVE (mu,k,d,value,terms)",negative_values[0],flush=True)
```
