```python
from collections import Counter
from itertools import combinations
from math import gcd, isqrt, prod
from sympy import factorint

H = 56
q = 41603007395040
roots = (5747051, 20185531, 39652741, 43168981)
a = roots[0]**2
assert gcd(a, q) == 1
indices = tuple((r*r-a)//q for r in roots)
assert all(a+i*q == r*r for i, r in zip(indices, roots))

def hits(a, q):
    return tuple(i for i in range(H+1)
                 if (v := a+i*q) >= 0 and isqrt(v)**2 == v)

print("benchmark:", hits(1, 24))
print("seed (a, q, indices):", a, q, indices)
windows = {j: hits(a+j*q, q) for j in range(indices[-1]-H, 1)}
print("inclusive start-shift range:", min(windows), max(windows))
print("window square-count histogram:", sorted(Counter(map(len, windows.values())).items()))
print("all hit sets are exactly the translated seed:",
      all(v == tuple(i-j for i in indices) for j, v in windows.items()))

# Recover the divisor split directly from the four roots, independently
# of the sieve's internal representation.
fac = factorint(q)
b = 2 if q % 2 == 0 else 1
weights = sorted(int(p**(e if p != 2 else max(0, e-2)))
                 for p, e in fac.items() if p != 2 or e > 2)
P, w = prod(weights), weights[-1]
kap = b*b*P//q
assert kap*q == b*b*P and len(weights) == 11
print("normalized weights:", weights, "kappa:", kap)
fold = tuple(r if (r-roots[0]) % (b*w) == 0 else -r for r in roots)
assert all((x-fold[0]) % (b*w) == 0 for x in fold)
pairs = list(combinations(range(4), 2))
def disagreements(pair):
    i,j = pair
    delta, sigma = fold[i]-fold[j], fold[i]+fold[j]
    assert all((delta % (b*u) == 0) != (sigma % (b*u) == 0) for u in weights)
    return {u for u in weights if delta % (b*u)}

for i,j in pairs:
    if fold[i]*fold[j] <= 0:
        continue
    F = sorted(disagreements((i,j)))
    if len(F) <= 3:
        omissions = [set()]
    elif len(F) == 4:
        omissions = [{F[0]}]
    elif len(F) == 5:
        omissions = [{u} for u in F if u <= F[0]*F[1]]
        if F[0]*F[1] <= F[-1]:
            omissions.append(set(F[:2]))
    else:
        continue
    for omit in omissions:
        E = set(F)-omit
        Cbits = set(weights)-{w}-set(F)
        for h,k in pairs:
            G = disagreements((h,k))
            if E & G or (i,j) == (h,k):
                continue
            t1,t2 = prod(omit-G),prod(omit&G)
            A,C1,C2 = prod(E),prod(Cbits-G),prod(Cbits&G)
            ds = (abs(fold[i]-fold[j]), abs(fold[i]+fold[j]),
                  abs(fold[h]-fold[k]), abs(fold[h]+fold[k]))
            divs = (b*w*C1*C2, b*A*t1*t2, b*w*A*C1*t1, b*C2*t2)
            assert all(x % d == 0 for x,d in zip(ds,divs))
            print("root-pair labels, (t1,t2,A,C1,C2), (n,l,M,L):",
                  (i,j), (h,k), (t1,t2,A,C1,C2), tuple(x//d for x,d in zip(ds,divs)))
```
