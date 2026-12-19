```python
from math import comb, factorial
from fractions import Fraction
from collections import Counter, defaultdict

# Test the DU boundary without enumerating all partitions: both proposed
# upper bounds on ||B*Av||^2 use only the two consecutive LIS rows.
S, K = 320, 42
T = S + K + 1
C = [[comb(n, i)**2 for i in range(n+1)] for n in range(T+1)]
E = [[C[n][i] - (comb(n, i)*comb(n, i-1) if i else 0)
      for i in range(n+1)] for n in range(T+1)]

# Gessel's radial Toda identity:
# D_{j-1}D_{j+1} = D_j (z D_j')' - z (D_j')^2,
# D_j = sum F_j(n) z^n/(n!)^2. Deconvolve in this normalization.
F = [[1]+[0]*T, [1]*(T+1)]
for j in range(1, K):
    prev, cur = F[-2:]
    nxt = []
    for n in range(len(cur)-1):
        rhs = sum(e*cur[i]*cur[n+1-i] for i,e in enumerate(E[n]) if e)
        rhs -= sum(C[n][i]*prev[i]*nxt[n-i]
                   for i in range(1,n+1) if prev[i])
        nxt.append(rhs)
    F.append(nxt)
assert all(F[2][s] == comb(2*s,s)//(s+1) for s in range(S+2))
assert all(F[K][s] == factorial(s) for s in range(K+1))
h = [[0 if j == 0 else F[j][s]-F[j-1][s] for j in range(K+1)]
     for s in range(S+2)]

counts = defaultdict(Counter)
first = {}
slices = defaultdict(dict)
for s in range(1,S+1):
    q = 0
    for k in range(1,min(K,s)+1):
        H, L = h[s][k], h[s][k-1]
        Q = h[s+1][k]-L
        g = s*H+q-Q
        p = Q-2*q
        assert min(g,p) >= 0
        if k >= 2:
            j = k-1
            u, r = divmod(s,j)
            # Extremal x=f^{mu+e1}/f^mu-1, for width j:
            # hook shape minimizes, maximally balanced column heights maximize.
            # The first-row hook product is (s+1) prod_i hook_i/(hook_i+1).
            lo = Fraction(s-j,j)
            hi = Fraction((s+1)*u*(u+j-r+1),(u+j+1)*(u+j-r))-1
            assert lo*L <= q <= hi*L
            base = ((s+1)*H+g-q)*L+(2*g-q)*q
            sec = base-H*((lo+hi)*q-lo*hi*L)
            # y=B*Av, so ||y||^2 <= ||Av||^2=p.
            proj = base-H*p
            for name,z in (("exact-extrema secant",sec),
                           ("projection",proj),("better of both",max(sec,proj))):
                counts[name][(z>0)-(z<0)] += 1
                if z<0:
                    if name not in first:
                        first[name] = (s,k,H,L,q,g,p,lo,hi,z)
                    slices[name].setdefault(s,[]).append(k)
        q = g

print("2 <= k <= min(s,%d), s <= %d" % (K,S))
for name,c in counts.items():
    print(name, "(negative,zero,positive)", tuple(c[i] for i in (-1,0,1)))
    print("first negative (s,k,H,L,q,g,p,lo,hi,bound) =",first.get(name))
    for s in (44,80,120,160,240,320):
        print("  s =",s,"negative widths",slices[name].get(s,[]))
```
