```python
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, permutations
from math import prod
from sympy.polys.rings import ring
from sympy import ZZ

# Certify a continuum, not just the previously sampled ray:
# independent sizes a on C5, b on the disjoint matching, c on all other bags.
edges = list(combinations(range(9), 2))
cyc = {tuple(sorted((i, (i+1) % 5))) for i in range(5)}
matching = {(5,6), (7,8)}
grp = [0 if e in cyc else 1 if e in matching else 2 for e in edges]
B = [[int(not set(e).isdisjoint(f)) for f in edges] for e in edges]
rows = [tuple(sum(B[i][j] for j in range(36) if grp[j] == h)
              for h in range(3)) for i in range(36)]
forms = sorted(set(rows))
typ = [forms.index(row) for row in rows]
T = sorted(set(zip(grp,typ)))
idx = [T.index(p) for p in zip(grp,typ)]
counts = Counter(idx)
sig = Counter()
for i in range(36):
    for j in range(36):
        common = [0]*len(T)
        for k in range(36):
            if B[i][k] and B[k][j]:
                common[idx[k]] += 1
        sig[min(grp[i],grp[j]),max(grp[i],grp[j]),B[i][j],tuple(common)] += 1

R,y,z = ring("y,z",ZZ)
def certificate(W):
    d = [sum(n*w for n,w in zip(row,W)) for row in forms]
    L = prod(d)
    ww = [W[h] for h,t in T]
    dd = [d[t] for h,t in T]
    q = [w * prod(d[:t]+d[t+1:]) for (h,t),w in zip(T,ww)]
    n = sum(counts[i]*w for i,w in enumerate(ww))
    u = sum(counts[i]*ww[i]*dd[i] for i in counts)
    wd2 = sum(counts[i]*ww[i]*dd[i]**2 for i in counts)
    fro = sum(m*W[h]*W[j]*(sum(a*b for a,b in zip(common,q))-bij*L)**2
              for (h,j,bij,common),m in sig.items())
    # P = I-J/n; R0 = B diag(1/d) B has the same row sums as B.
    # A+P R0 P has constant/mixed energy delta^2+2 Var(d/n)
    # and centered energy ||R0-B||_F^2/n^2, after normalization by n^2.
    den = 16*n**4*L**2
    num = (9*n**4-16*((n*n-u)**2+2*n*wd2-2*u*u))*L**2 - 16*n*n*fro
    return num,den

def coeff_bound(p,q):
    assert set(p) <= set(q) and all(v>0 for v in q.values())
    return min(F(int(p.get(key,0)),int(v)) for key,v in q.items())
def evaluate(p,Y,Z):
    return sum(int(v)*Y**i*Z**j for (i,j),v in p.items())

p,q = certificate([y,z,R.one])
assert F(evaluate(p,176,198),evaluate(q,176,198)) == (
    F(17091989188978063547972940773641,186065813213484813286563600)/1305**2)
print("degree forms (coefficients of a,b,c):",forms,
      "number of entry signatures:",len(sig))
print("unrestricted monomial ratio lower bound:",coeff_bound(p,q))
bounds = []
for pi in permutations(range(3)):
    # By homogeneity set the smallest size to 1; y,z are nonnegative gaps.
    W = [None]*3
    for i,w in zip(pi,(R.one,1+y,1+y+z)):
        W[i] = w
    p,q = certificate(W)
    v = coeff_bound(p,q)
    bounds.append(v)
    print("order small to large","".join("abc"[j] for j in pi),
          "num/den terms",len(p),len(q),"lower bound",v,
          "floor ppb",v*10**9//1)
print("uniform lower bound on 9/16 - ||A+Y(theta=1,t=1)||_F^2/n^2:",
      min(bounds),flush=True)
```
