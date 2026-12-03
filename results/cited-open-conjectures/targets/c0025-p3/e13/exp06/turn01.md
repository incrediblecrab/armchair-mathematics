```python
from collections import Counter
from fractions import Fraction as F
from functools import cache
from itertools import combinations, product
from math import gcd, lcm
from sympy import Poly, divisors, factorint, mobius, symbols

# Direct fixed-point count for PSU_4(2), over F4 = F2[w]/(w^2+w+1).
mul = ((0,0,0,0), (0,1,2,3), (0,2,3,1), (0,3,1,2))
bar = (0,1,3,2)

def h(x, y):
    a,b,c,d = (mul[i][bar[j]] for i,j in zip(x,y))
    return a ^ b ^ c ^ d

def normalize(x):
    inv = bar[next(a for a in x if a)]
    return tuple(mul[inv][a] for a in x)

lines = [x for x in product(range(4), repeat=4) if next((a for a in x if a), 0) == 1]
L = [x for x in lines if h(x,x)]
idx = {x:i for i,x in enumerate(L)}
# Each nondegenerate plane over F4 has exactly two nonsingular lines.
planes = [p for p in combinations(range(len(L)),2) if h(L[p[0]],L[p[1]]) == 0]
pairs = []
for p in planes:
    comp = tuple(i for i,x in enumerate(L) if all(h(x,L[j]) == 0 for j in p))
    assert len(comp) == 2
    if p < comp:
        pairs.append((p,comp))
P = [p for pair in pairs for p in pair]
assert len(pairs) == 120 and set(P) == set(planes)
pi = {p:i for i,p in enumerate(P)}

# A transvection x -> x + h(x,v)v has determinant one for isotropic v.
tables = []
for v in lines:
    if h(v,v):
        continue
    line_image = []
    for x in L:
        a = h(x,v)
        line_image.append(idx[normalize(tuple(b ^ mul[a][c] for b,c in zip(x,v)))])
    perm = bytes(pi[tuple(sorted((line_image[i],line_image[j])))] for i,j in P)
    tables.append(perm + bytes(range(len(P),256)))

identity = bytes(range(len(P)))
group, stack = {identity}, [identity]
while stack:
    g = stack.pop()
    for t in tables:
        gt = g.translate(t)
        if gt not in group:
            group.add(gt)
            stack.append(gt)
assert len(group) == 2**6 * (2**2-1) * (2**3+1) * (2**4-1)

def order(g):
    seen = bytearray(len(g))
    result = 1
    for i in range(len(g)):
        if not seen[i]:
            k = 0
            while not seen[i]:
                seen[i] = 1
                i = g[i]
                k += 1
            result = lcm(result,k)
    return result

hit, missed_orders = Counter(), Counter()
fixed_sum = 0
for g in group:
    keep = sum(g[i] == i for i in range(0,len(P),2))
    swap = sum(g[i] == i+1 for i in range(0,len(P),2))
    hit[bool(keep),bool(swap)] += 1
    fixed_sum += keep + swap
    if not (keep or swap):
        missed_orders[order(g)] += 1
assert fixed_sum == len(group)  # transitivity on unordered decompositions
D = hit[False,False]
print("PSU4(2): degree, D, |G|, delta:", len(pairs), D, len(group), F(D,len(group)))
print("counts by (can preserve both, can exchange):", sorted(hit.items()))
print("derangements by element order:", sorted(missed_orders.items()))

def Q(q,d):
    return q**d - (-1)**d

def discarded(q,d,odd):
    return sum(Q(q,d//p) for p in factorint(d)) + (Q(q,d//2) if odd and d%2 == 0 else 0)

@cache
def good(q,d):
    # Mobius inversion removes shorter orbits. In odd characteristic
    # subtract exact-length solutions to alpha^((-q)^(d/2)-1) = -1.
    n = 0
    for e in divisors(d):
        t = Q(q,e)
        bad = 0
        if q%2 and d%2 == 0:
            b = gcd(t,(-q)**(d//2)-1)
            bad = b if (t//b)%2 == 0 else 0
        n += int(mobius(d//e))*(t-bad)
    assert n%d == 0 and n >= Q(q,d)-discarded(q,d,q%2)
    return n

# Independently verify the inversion by walking actual exponent orbits.
checks = 0
for q in (2,3,4,5,7,8,9):
    for d in range(3,10):
        N = Q(q,d)
        if N > 100000:
            continue
        visited = bytearray(N)
        count = 0
        for k in range(N):
            if visited[k]:
                continue
            orbit, j = [], k
            while not visited[j]:
                visited[j] = 1
                orbit.append(j)
                j = -q*j % N
            if len(orbit) == d and not (q%2 and (k+N//2)%N in orbit):
                count += d
        assert count == good(q,d)
        checks += 1
print("independent exponent-orbit checks:", checks)

qs = [q for q in range(2,33) if len(factorint(q)) == 1]
grid = [(sum(F(good(q,d), d*Q(q,d)) for d in range(m+1,2*m)),m,q)
        for q in qs for m in range(3,33)]
print("grid size; minimum (exact screened mass,m,q):", len(grid), min(grid))
print("m=2, q=2,3,4,5 screened masses:", [str(F(good(q,3),3*Q(q,3))) for q in (2,3,4,5)])

# Uniform certificates, not extrapolations from the grid.
x = symbols("x")
for d in range(4,8):
    constants = []
    for base,odd in ((2,False),(3,True)):
        q = x+base
        coeff = Poly(Q(q,d)-3*discarded(q,d,odd),x).all_coeffs()
        assert min(coeff) >= 0
        constants.append(int(coeff[-1]))
    print("d, constant terms of nonnegative-coefficient certificates (even,odd):", d, constants)

# d>=8: with r=floor(d/2), the distinct d/p lie in [1,r].
# sum_{j<=r} Q_j <= 2*q^r+1, and the extra swap term <= q^r+1.
# Hence discarded <= 4*t+1, Q_d >= t^2-1, where t=q^r >= 16.
print("tail polynomial coefficients in t-16:",
      Poly((x+16)**2-1-3*(4*(x+16)+1),x).all_coeffs())
print("uniform margins over target, m>=3 and m=2 q>=3:",
      F(8,27)-F(89,325), F(2,7)-F(89,325))
```
