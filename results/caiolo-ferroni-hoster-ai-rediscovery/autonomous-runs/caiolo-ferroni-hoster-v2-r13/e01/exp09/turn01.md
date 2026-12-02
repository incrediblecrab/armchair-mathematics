```python
from collections import Counter, defaultdict
from functools import cache
from itertools import product
from math import comb, factorial, prod
import numpy as np

# Theorem 4.9 followed by flag h-to-f inclusion-exclusion.
# Both flag enumerators are symmetric in the successive rank increments.
W = defaultdict(lambda: [0]*4)
for S in range(32):
    if S & (S << 1):
        continue
    U = 63 ^ S
    T = U
    while True:
        ranks = [i+1 for i in range(6) if T >> i & 1]
        d = tuple(sorted(b-a for a,b in zip([0]+ranks, ranks)))
        W[d][S.bit_count()] += (-1)**(U.bit_count()-T.bit_count())
        if not T:
            break
        T = (T-1) & U

def disc(g):
    a,b,c,d = g  # ascending gamma coefficients
    return b*b*c*c - 4*a*c**3 - 4*b**3*d - 27*a*a*d*d + 18*a*b*c*d

def projective(q):
    B = [[0]*7 for _ in range(7)]
    B[0][0] = 1
    for h in range(1,7):
        B[h][0] = 1
        for k in range(1,h+1):
            B[h][k] = B[h-1][k-1] + q**k*B[h-1][k]
    G = np.zeros((4,7), dtype=object)
    for d,w in W.items():
        for p in product(*(range(h+1) for h in d)):
            f = [h-e for h,e in zip(d,p)]
            k = sum(f)
            v = factorial(k)//prod(factorial(e) for e in f)
            rem = 6
            for e in p:
                v *= B[rem][e]
                rem -= e
            for j in range(4):
                G[j,k] += w[j]*v
    return G  # coefficients of binom(n,k)

def choose_row(n):
    return [comb(n,k) for k in range(7)]

assert list(projective(1) @ choose_row(1)) == [1,114,720,272]

@cache
def jumps(d):
    ans = Counter()
    for i in range(len(d)):
        for j in [None]+list(range(i,len(d))):
            v = list(d)
            v[i] -= 1
            if j is not None:
                v[j] -= 1
            if min(v) >= 0:
                ans[tuple(sorted(t for t in v if t)), int(i != j)] += 1
    return ans

def lines(s):
    @cache
    def coeff(d,i,j):
        if not i+j:
            return int(not d)
        if not i+j <= sum(d) <= 2*(i+j):
            return 0
        ni,nj,t = (i-1,j,s) if i else (0,j-1,3)
        return sum(mult*(t if pt else 1)*coeff(e,ni,nj)
                   for (e,pt),mult in jumps(d).items())
    G = np.zeros((4,7,7), dtype=object)
    for d,w in W.items():
        for i in range(7):
            for j in range(7-i):
                v = coeff(d,i,j)
                for k in range(4):
                    G[k,i,j] += w[k]*v
    coeff.cache_clear()
    return G  # coefficients of binom(m,i) binom(n,j)

def fd(A,axis):
    A = np.moveaxis(A,axis,0)
    B = np.empty_like(A)
    for i in range(len(A)):
        B[i] = A[0]
        A = A[1:] - A[:-1]
    return np.moveaxis(B,0,axis)

def summarize(name,A):
    bad = np.argwhere(A<0)
    print(name, "shape", A.shape, "negative", len(bad),
          "zero", int(np.count_nonzero(A==0)),
          "first negative indices", bad[:4].tolist())

# Degrees of Delta: <=60 in q (a PG flag has degree <=15),
# <=24 in every other parameter (each flag consumes at most six ranks).
# Full forward-difference tables give exact multivariate Newton expansions.
C = np.array([choose_row(n) for n in range(1,28)],dtype=object)
P = np.empty((61,25),dtype=object)
for q in range(2,63):
    g = projective(q) @ C[:25].T
    P[q-2] = disc(g)
    if q in (2,3,4):
        print("PG q,n",q,1,"gamma",g[:,0].tolist(),"Delta",P[q-2,0])
summarize("PG values (q,n) origin (2,1)", P)
PN = fd(P,1)
print("PG fixed-q Newton failures in n:", [q+2 for q in range(61) if min(PN[q])<0])
summarize("PG joint Newton coefficients",fd(PN,0))

L = np.empty((25,27,27),dtype=object)
for s in range(4,29):
    g = C @ lines(s) @ C.T
    L[s-4] = disc(g)
    if s==4:
        for m,n in [(1,3),(2,2),(3,1)]:
            print("lines m,n,s",m,n,s,"gamma",g[:,m-1,n-1].tolist(),
                  "Delta",L[0,m-1,n-1])
for m,n in [(1,3),(2,2),(3,1)]:
    A = L[:,m-1:m+24,n-1:n+24]
    summarize(f"line values (s,m,n) origin (4,{m},{n})",A)
    B = fd(A,0)
    print("line fixed-count Newton failures in s:",
          int(np.count_nonzero(np.any(B<0,axis=0))))
    summarize("line joint Newton coefficients",fd(fd(B,1),2))
```
