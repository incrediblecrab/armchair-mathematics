```python
from collections import Counter
from functools import cache
from hashlib import sha256
from itertools import product
from math import comb, factorial
import numpy as np

# Independent seed conversion: Schur Gram matrix for the defining Macdonald
# scalar product, followed by the paper's SSYT charge formula for [P_mu(t)]s_nu.
lam, mu, k = (7, 5, 3), (5, 4, 3, 2, 1), 2
n = sum(lam)

@cache
def partitions(s, cap):
    if not s:
        return ((),)
    return tuple((a,) + p for a in range(min(s, cap), 0, -1)
                 for p in partitions(s-a, a))

def dom(p, u):
    return all(sum(p[:i]) >= sum(u[:i]) for i in range(1, len(u)+1))

@cache
def cells(p):
    return frozenset((i,j) for i,a in enumerate(p) for j in range(a))

@cache
def rim_removals(p, size):
    out = []
    for u in partitions(sum(p)-size, sum(p)-size):
        if not cells(u) <= cells(p):
            continue
        skew = cells(p) - cells(u)
        if any((i+1,j) in skew and (i,j+1) in skew and (i+1,j+1) in skew
               for i,j in skew):
            continue
        stack = [next(iter(skew))]
        seen = set(stack)
        while stack:
            i,j = stack.pop()
            for v in ((i-1,j),(i+1,j),(i,j-1),(i,j+1)):
                if v in skew and v not in seen:
                    seen.add(v)
                    stack.append(v)
        if len(seen)==size:
            out.append((u, (-1)**(len({i for i,j in skew})-1)))
    return out

@cache
def character(p, alpha):
    if not alpha:
        return int(not p)
    return sum(s * character(u, alpha[1:]) for u,s in rim_removals(p, alpha[0]))

classes = partitions(n,n)
shapes = [p for p in classes if p!=lam and dom(lam,p)] + [lam]
X = np.array([[character(p,a) for a in classes] for p in shapes], dtype=object)
F = factorial(n)
weights = []
for a in classes:
    z = 1
    for i,m in Counter(a).items():
        z *= i**m * factorial(m)
    # (1-t^(2i))/(1-t^i) = 1+t^i, once per cycle of length i.
    w = [F//z] + [0]*n
    for i in a:
        for j in range(n,i-1,-1):
            w[j] += w[j-i]
    weights.append(w)
weights = np.array(weights, dtype=object)
gram = []
for b in range(n+1):
    g = (X*weights[:,b]) @ X.T
    assert np.all(g % F == 0)
    gram.append(g//F)
assert np.array_equal(gram[0], np.eye(len(shapes), dtype=object))

# The normalized integral form has leading Schur coefficient H.
H = [1]
for i,j in cells(lam):
    a = lam[i]-1-j
    l = sum(row>j for row in lam[i+1:])
    H = np.convolve(np.array(H,dtype=object), [1]*(k*a+l+1)).tolist()
D = len(H)-1
v = []
for d in range(D+n+1):
    rhs = np.zeros(len(shapes), dtype=object)
    rhs[-1] = H[d] if d<=D else 0
    for b in range(1,min(d,n)+1):
        rhs[:-1] -= gram[b][:-1,:] @ v[d-b]
    v.append(rhs)
# This checks polynomial orthogonality exactly, including the tail:
# the Gram matrix has degree n, so there are no untested equations.
assert all(not np.any(row) for row in v[D+1:])

@cache
def removals(p,r):
    return tuple(tuple(x for x in u if x)
                 for u in product(*(range(b,a+1) for a,b in zip(p,p[1:]+(0,))))
                 if sum(p)-sum(u)==r)

def tableaux(p,L):
    if L==0:
        assert not p
        yield ()
        return
    for u in removals(p,mu[L-1]):
        if len(u)>L-1 or not dom(u,mu[:L-1]):
            continue
        for small in tableaux(u,L-1):
            yield tuple((small[i] if i<len(u) else ()) +
                        (L,)*(a-(u[i] if i<len(u) else 0))
                        for i,a in enumerate(p))

def charge(T):
    w = [x for row in T for x in reversed(row)]
    total = 0
    while w:
        prev, index, marked = -1, 0, set()
        for letter in range(1,len(mu)+1):
            if letter not in w:
                break
            try:
                at = w.index(letter,prev+1)
            except ValueError:
                at = w.index(letter)
                index += 1
            total += index
            marked.add(at)
            prev = at
        w = [x for i,x in enumerate(w) if i not in marked]
    return total

C = Counter()
count = 0
for j,p in enumerate(shapes):
    if len(p)>len(mu) or not dom(p,mu):
        continue
    K = Counter(charge(T) for T in tableaux(p,len(mu)))
    count += sum(K.values())
    for d in range(D+1):
        if v[d][j]:
            for c,m in K.items():
                C[d+c] += v[d][j]*m
support = sorted(d for d,z in C.items() if z)
lo,hi = support[0],support[-1]
coeff = [C[d] for d in range(hi+1)]
assert support == list(range(6,89))
assert min(coeff[lo:])==1 and coeff[lo]==coeff[hi]==1
assert C[47]==1219669826 and sum(coeff)==26899817472
print("independent scalar-product conversion: Gram dimension",len(shapes),
      "Gram degree",n,"normalized Schur degree",D,"SSYT enumerated",count)
print("seed k=2 support", (lo,hi), "positive coefficients",len(support),
      "[t^47]",C[47],"C(1)",sum(coeff))
print("first and last eight nonzero coefficients:",coeff[lo:lo+8],coeff[-8:])
print("SHA256 of comma-separated coefficients from degree 0:",
      sha256(",".join(map(str,coeff)).encode("ascii")).hexdigest())
```
