```python
from collections import Counter
from itertools import combinations
from fractions import Fraction as F
from math import comb, prod
import sympy as sp

# Check the bivariate factorization before specializing q or dividing by (1-t)^2.
def factored(R):
    D = Counter()
    for b in range(1, R-1):
        for a in range(1, b+1):
            H = a*R - comb(a, 2)
            for j in range(R-1-b):
                D[a+b+1, j] += 1
                D[a+b, j+R-a] -= 1
                D[b-a+1, j+H] -= 1
                D[b-a, j+H+R-a] += 1
    return {p:v for p,v in D.items() if v}

def literal(R):
    X = [(r,c) for r in range(R) for c in range(R-r)]
    n = len(X)
    ix = {x:i for i,x in enumerate(X)}
    south = [ix.get((r-1,c), n) for r,c in X]
    triples = [(i,south[i],ix[r,h]) for i,(r,c) in enumerate(X)
               for h in range(c+1,R-r)]
    D = Counter((0,j) for j in range(n))
    D.subtract((c,r) for r,c in X)
    f = [1]*n + [3]
    for i,h in combinations(range(n),2):
        r,c = X[i]
        v,b = X[h]
        D[c+b,r+v] += 1
        f[i] = f[h] = 2
        maj = sum(R-X[u][0]-X[u][1] for u in (i,h) if f[u]>f[south[u]])
        inv = sum((int(f[a]>f[g])+int(f[z]<=f[g])+int(f[a]<=f[z])==1)
                  for a,g,z in triples)
        D[inv,maj+1] -= 1
        f[i] = f[h] = 1
    return {p:v for p,v in D.items() if v}

for R in range(1,10):
    assert literal(R) == factored(R), R
print("Literal binary HHL equals telescoped four-corner factorization for R=1,...,9.")

def bracket(h,t):
    return (t**h-1)//(t-1)

def formula(R,k,t):
    n,N = comb(R+1,2),comb(R+1,3)
    return prod(bracket(h,t) for h in range(1,n-2))*sum(
        t**(k*(N-a-b-1))*bracket(R-1-b,t)*bracket(k+R-a,t)*
        bracket(a*(2*k+R)-comb(a,2),t)
        for b in range(1,R-1) for a in range(1,b+1))

# Independent conversion using only monomial triangularity, the defining
# p_alpha scalar products, and the integral hook factor. No filling statistics.
def partitions(n,cap):
    if not n:
        yield ()
    for h in range(1,min(cap,n)+1):
        for p in partitions(n-h,h):
            yield (h,)+p

R = 4
lam = (4,3,2,1)
n = sum(lam)
mu = (3,)+(1,)*(n-3)
parts = sorted(partitions(n,n))
def p_in_m(alpha):
    row = {():1}
    for r in alpha:
        new = Counter()
        for beta,v in row.items():
            for old in {0,*beta}:
                u = list(beta)
                if old: u.remove(old)
                u.append(r+old)
                new[tuple(sorted(u,reverse=True))] += v*u.count(r+old)
        row = new
    return [row.get(beta,0) for beta in parts]
A = sp.Matrix([p_in_m(p) for p in parts])
m_in_p = [[F(x) for x in row] for row in A.inv().tolist()]
A = [[int(x) for x in row] for row in A.tolist()]
last, target = parts.index(lam), parts.index(mu)

def monic(q,t):
    weights = [prod(r**m*int(sp.factorial(m)) for r,m in Counter(p).items())*
               prod(F(1-q**r,1-t**r) for r in p) for p in parts]
    orth,duals,mon = [],[],[]
    for i in range(last+1):
        u = m_in_p[i].copy()
        for v,w in zip(orth,duals):
            coeff = sum(a*b for a,b in zip(u,w))
            if coeff:
                u = [a-coeff*b for a,b in zip(u,v)]
        norm = sum(a*a*w for a,w in zip(u,weights))
        duals.append([a*w/norm for a,w in zip(u,weights)])
        orth.append(u)
        mon.append([sum(x*row[j] for x,row in zip(u,A)) for j in range(i+1)])
        assert mon[-1][-1]==1
    return mon

for t in (2,3):
    hl = monic(0,t)
    for k in (1,2,5):
        row = monic(t**k,t)[last].copy()
        for j in range(last,target,-1):
            c = row[j]
            for i,v in enumerate(hl[j]):
                row[i] -= c*v
        hook = prod(bracket(k*(l-c-1)+sum(u>c for u in lam[r+1:])+1,t)
                    for r,l in enumerate(lam) for c in range(l))
        ans = hook*row[target]
        assert ans==formula(R,k,t)
        print("Independent HL monomial elimination (R,k,t,C):",R,k,t,int(ans))
```
