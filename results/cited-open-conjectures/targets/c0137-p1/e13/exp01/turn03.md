```python
from collections import Counter, defaultdict
from functools import lru_cache
from hashlib import sha256
from itertools import combinations
from math import lcm, prod
import sympy as sp

x = sp.Symbol("x")
N = 7*8191
phi = list(range(N+1))
rad = [1]*(N+1)
largest = [0]*(N+1)
for p in range(2, N+1):
    if phi[p] == p:
        for t in range(p, N+1, p):
            phi[t] -= phi[t]//p
            rad[t] *= p
            largest[t] = p

groups = defaultdict(list)
for t in range(2,N+1):
    if phi[t] < 8192:
        groups[phi[t]].append(t)

@lru_cache(None)
def polys(r):
    P = sp.cyclotomic_poly(r, x, polys=True)
    T = sp.Poly.from_dict({(r,):1,(0,):-1}, x, domain=sp.ZZ)
    Q = T.exquo(P)
    return tuple(map(int,P.all_coeffs())), tuple(map(int,Q.all_coeffs()))

def corr(a,j):
    return sum(a[i]*a[i+j] for i in range(len(a)-j))

@lru_cache(None)
def invnorm2(v):
    # For squarefree v=p*r, Psi_v(x)=Psi_r(x^p)*Phi_r(x).
    # Dilation from v=rad(t) to t does not change the norm.
    p = largest[v]
    P,Q = polys(v//p)
    last = min(len(Q)-1,(len(P)-1)//p)
    return corr(P,0)*corr(Q,0) + 2*sum(
        corr(Q,j)*corr(P,p*j) for j in range(1,last+1))

for t in (2,4,6,30,105,385,884,1680,3003):
    assert invnorm2(rad[t]) == corr(polys(t)[1],0)

small_pairs = 0
small_even_content = 0
for D,ts in groups.items():
    if D >= 342 or len(ts) < 2:
        continue
    buckets = defaultdict(list)
    for t in ts:
        f = polys(t)[0]
        parities = tuple(a % 2 for a in f)
        for u in buckets[parities]:
            g = polys(u)[0]
            assert D % 2 == 0
            assert all(f[j]+g[j] == 0 for j in range(1,D,2))
            assert t == 2*u and u % 2 == 1
            small_even_content += 1
        buckets[parities].append(t)
    small_pairs += len(ts)*(len(ts)-1)//2
print("D<342: pairs, content-2 pairs (all even reciprocal sums):",
      small_pairs, small_even_content)

counts = Counter()
new = []
old = []
for D,ts in sorted(groups.items()):
    if D < 342 or len(ts) < 2:
        continue
    norm = {t:invnorm2(rad[t]) for t in ts}
    bound = 1 << (2*D)
    for n,m in combinations(ts,2):
        counts["tested"] += 1
        Z = lcm(n,m)**2 * max(norm[n],norm[m])
        if Z**25 < bound:
            counts["25 separation"] += 1
        elif Z**24 < bound:
            new.append((D,n,m))
        else:
            old.append((D,n,m))

print("nonreciprocal finite separation:", dict(counts))
print("old marginal count and D range:",len(old),min(d for d,n,m in old),
      max(d for d,n,m in old))
print("new marginal count, by D:",len(new),sorted(Counter(d for d,n,m in new).items()))
print("new marginal table first 10:", new[:10])
print("new table SHA256, ASCII 'D,n,m\\n' sorted:",sha256(
    ''.join(f'{d},{n},{m}\n' for d,n,m in new).encode()).hexdigest())
print("new marginal pairs with either index dividing the other:",
      [(d,n,m) for d,n,m in new if m%n == 0])
assert counts["tested"] == counts["25 separation"] + len(new) + len(old)
assert len(old) == 2088 and max(d for d,n,m in old) < 25*34

D,k = 8192,6
b = 2**(k-2)
num,den = 4*((k+1)*D)**(b+2),4**b
assert num**25 < (1<<D)*den**25
assert (D+1)**(25*(b+2)) < 2*D**(25*(b+2))
print("8192 <= D < 16384: k=6 endpoint and one-step propagation pass")
```
