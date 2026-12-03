```python
from collections import Counter
from functools import cache
from math import comb
from sympy import Poly, symbols

z = symbols("z")
L, M = (4,3,3,2,2), (3,3,2,2,2,2)
n = sum(L)
def P(x):
    return Poly(x, z, domain="ZZ")
def stat(a):
    return sum(i*v for i,v in enumerate(a))
def dom(a,b):
    return all(sum(a[:i]) >= sum(b[:i]) for i in range(1,max(len(a),len(b))+1))
def parts(s, cap):
    if not s:
        yield ()
    for v in range(1,min(cap,s)+1):
        for tail in parts(s-v,v):
            yield (v,)+tail

interval = sorted(a for a in parts(n,L[0]) if dom(L,a) and dom(a,M))
h = stat(M)-stat(L)
assert h == 8

def charge(word):
    total = 0
    while word:
        used = set()
        pos, index = -1, 0
        for v in range(1,max(word)+1):
            hits = [j for j,x in enumerate(word) if x == v]
            nxt = next((j for j in hits if j > pos), hits[0])
            index += nxt < pos
            total += index
            used.add(nxt)
            pos = nxt
        word = [x for j,x in enumerate(word) if j not in used]
    return total

@cache
def K(a,b):
    if not dom(a,b):
        return P(0)
    cells = [(i,j) for i,v in enumerate(a) for j in range(v)]
    rows = [[0]*v for v in a]
    left = list(b)
    counts = Counter()
    def fill(p):
        if p == len(cells):
            counts[charge([v for row in rows for v in reversed(row)])] += 1
            return
        i,j = cells[p]
        lo = max(rows[i][j-1] if j else 1, rows[i-1][j]+1 if i else 1)
        for v in range(lo,len(b)+1):
            if left[v-1]:
                left[v-1] -= 1
                rows[i][j] = v
                fill(p+1)
                left[v-1] += 1
    fill(0)
    k = P(sum(c*z**e for e,c in counts.items()))
    assert k.degree() == stat(b)-stat(a) and k.LC() == 1
    return k

# U[a] = z^8 [P_M(1/z)] P_a(z). Solve K(z) U = z^8 K(1/z)[:,M].
U = {}
for a in interval:
    u = P(sum(c*z**(h-e) for (e,),c in K(a,M).terms()))
    for b in U:
        if dom(a,b):
            u -= K(a,b)*U[b]
    U[a] = u

# Strictly lower part of p_1 d/dp_1 P_L: one-box skew branching and Pieri.
linear = {}
for x in set(L):
    eta = list(L)
    eta.remove(x)
    if x > 1:
        eta.append(x-1)
    remove = P(1-z**eta.count(x-1) if x > 1 else 1)
    for y in set(eta) | {0}:
        v = eta.copy()
        if y:
            v.remove(y)
        v.append(y+1)
        a = tuple(sorted(v,reverse=True))
        if a in U and a != L:
            add = P(sum(z**j for j in range(a.count(y+1))))
            linear[a] = linear.get(a,P(0)) + remove*add

hooks = [(v-j, 1+sum(w >= j for w in L[i+1:]))
         for i,v in enumerate(L) for j in range(1,v+1)]
arm1 = P(sum(z**l for a,l in hooks if a == 1))
arm0 = P(1)
for a,l in hooks:
    if a == 0:
        arm0 *= P(1-z**l)
assert arm0 == P((1-z)**5*(1+z)**2)
assert sum(a for a,l in hooks) == 14

# Reversed normalized coefficient through z^(2k-1) is (A+z^k B)/(1-z)^9.
A = P((1+z)**2)*U[L]
B = P((1+z)**2)*(sum((c*U[a] for a,c in linear.items()),P(0)) - arm1*U[L])
def coeff(poly,d):
    return sum(int(c)*comb(d-e+8,8) for (e,),c in poly.terms() if e <= d)

print("interval size:",len(interval), "linear P terms:", {a:str(c.as_expr()) for a,c in linear.items()})
print("A, B ascending coefficients:", *([int(p.nth(i)) for i in range(p.degree()+1)] for p in (A,B)), sep="\n")
for k in (11,17,31):
    vals = [coeff(A,r)+coeff(B,r-k) for r in range(k,2*k)]
    D = 14*k+stat(M)
    print("k, degree range in decreasing order:",k,(D-k,D-2*k+1))
    print("band in that order:",vals)
    print("at r=k+3: degree, baseline, correction, total:",
          D-k-3,coeff(A,k+3),coeff(B,3),vals[3])
    print("negative hits:",[(D-k-i,c) for i,c in enumerate(vals) if c < 0])
```
