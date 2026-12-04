```python
from math import comb, factorial
from functools import cache
from fractions import Fraction
from collections import defaultdict

@cache
def C(n,k):
    return comb(n,k) if 0 <= k <= n else 0

@cache
def H(s,q):
    # v=s-j, where j counts marks from 18.
    G = [C(s,g)*sum(C(s,v)*C(s,v-g)*C(2*s-v,2*s-q)
                    for v in range(g,s+1)) for g in range(s+1)]
    return [sum(G[g]*C(s+g,d) for g in range(s+1)) for d in range(2*s+1)]

def a(s,N,q):
    if q > 2*N:
        return 0
    assert 2*N >= s
    h = H(s,q)
    z = C(2*N,q)*sum(h[d]*C(N+d,N)*C(2*N-q+d,N)*C(2*N-s,q-d)
                       for d in range(q+1))
    v,r = divmod(z,C(2*N,N))
    assert not r
    return v

# Check the slow weight's factorization into interval-log-concave kernels
# of individual indices and differences. The omitted C(s,v-g) already
# has that form.
count = 0
for s in range(1,9):
    for q in range(2*s+1):
        for v in range(min(s,q)+1):
            for g in range(v+1):
                for d in range(s+g+1):
                    den = (factorial(s-g)*factorial(d)*factorial(s+g-d)
                           *factorial(v)*factorial(2*s-q)*factorial(q-v))
                    assert (C(s,g)*C(s,v)*C(2*s-v,2*s-q)*C(s+g,d)*den
                            == factorial(s)**4*C(s+g,s)*C(2*s-v,s))
                    count += 1
print("exact slow factor identities",count)

# Independent Laurent expansions, using only Ptolemy on the nonagon.
S = ((0,3),(3,6),(0,6),(0,2),(3,5),(6,8))
zero = (0,)*6
one = {zero:1}
def mul(A,B):
    D = defaultdict(int)
    for x,m in A.items():
        for y,n in B.items():
            D[tuple(a+b for a,b in zip(x,y))] += m*n
    return D

@cache
def p(i,j):
    if j == i+1 or (i,j)==(0,8):
        return one
    if (i,j) in S:
        return {tuple(int(k==(i,j)) for k in S):1}
    for l,r in S:
        if i<l<j<r or l<i<r<j:
            b,c,d,e = sorted((i,j,l,r))
            prod = mul(p(b,c),p(d,e))
            for k,n in mul(p(b,e),p(c,d)).items():
                prod[k] += n
            unit, = p(l,r)
            return {tuple(x-y for x,y in zip(k,unit)):n for k,n in prod.items()}
    raise AssertionError((i,j))

fast = mul(p(1,5),p(2,5))
slow = mul(mul(p(5,7),p(1,7)),p(1,8))
base = one
checks = 0
for s in (1,2):
    base = mul(base,slow)
    D = base
    for N in range(4):
        row = tuple(D.get((-s,s-2*N,-s,-N,q,-s),0) for q in (s-1,s,s+1))
        for q,z in zip((s-1,s,s+1),row):
            if 2*N>=s or q>2*N:
                assert a(s,N,q)==z, (s,N,q,z)
                checks += 1
        if (s,N)==(2,3):
            print("Ptolemy row, determinant:",row,row[1]**2-row[0]*row[2])
        if N<3:
            D = mul(D,fast)
print("independent Ptolemy coefficient checks",checks)

# Predicted stronger bound from difference kernels:
# a(q)*(2s-q)! / C(2N,q) should itself be log-concave.
checked = 0
closest = None
for s in range(1,61):
    for N in sorted(set(range((s+2)//2,2*s+3)) | {5*s,100*s}):
        L,M,R = (a(s,N,q) for q in (s-1,s,s+1))
        if not L*R:
            continue
        top = s*s*(2*N-s)*M*M
        bot = (s+1)**2*(2*N-s+1)*L*R
        assert top >= bot, (s,N)
        checked += 1
        if closest is None or top*closest[1] < bot*closest[0]:
            closest = top,bot,s,N
print("strong-bound checks",checked,"least observed ratio to bound: s,N, floor(10^9 ratio)",
      *closest[2:],10**9*closest[0]//closest[1])
```
