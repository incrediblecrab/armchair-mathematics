```python
from itertools import combinations
from collections import Counter
import numpy as np

# Dual of a non-Pappus orientation. Labels: A,B,C,D,E,F,X,Y,Z.
labels = "ABCDEFXYZ"
n = len(labels)
E = (1 << n) - 1
points = [(0,0,1), (1,0,1), (3,0,1), (0,1,1), (2,1,1), (7,1,1),
          (2,1,3), (21,3,10), (19,2,7)]

def det(a,b,c):
    return (a[0]*(b[1]*c[2]-b[2]*c[1])
            - a[1]*(b[0]*c[2]-b[2]*c[0])
            + a[2]*(b[0]*c[1]-b[1]*c[0]))

def parity(t):
    return (-1)**sum(x > y for i,x in enumerate(t) for y in t[i+1:])

def mask(t):
    return sum(1 << x for x in t)

def chi(table,t):
    return 0 if len(set(t)) < len(t) else parity(t)*table[tuple(sorted(t))]

primal = {}
for t in combinations(range(n),3):
    d = det(*(points[i] for i in t))
    primal[t] = (d > 0) - (d < 0)
assert primal[6,7,8] == 0
primal[6,7,8] = 1
rank = 6
dual = {}
for t in combinations(range(n),rank):
    c = tuple(i for i in range(n) if i not in t)
    dual[t] = parity(t+c)*primal[c]

def verify_gp(table,r):
    count = 0
    for a in combinations(range(n),r-1):
        for b in combinations(range(n),r+1):
            signs = {(-1)**i * chi(table,a+(x,)) * chi(table,b[:i]+b[i+1:])
                     for i,x in enumerate(b)} - {0}
            assert signs in (set(), {-1,1}), (a,b,signs)
            count += 1
    return count

print("signed Grassmann-Pluecker checks, primal/dual:",
      verify_gp(primal,3), verify_gp(dual,rank))

bases = [mask(t) for t,v in dual.items() if v]
rk = [max((s & b).bit_count() for b in bases) for s in range(E+1)]
cocircuits = set()
for h in combinations(range(n),rank-1):
    signs = [chi(dual,h+(i,)) for i in range(n)]
    a = mask(i for i,x in enumerate(signs) if x > 0)
    b = mask(i for i,x in enumerate(signs) if x < 0)
    if a or b:
        cocircuits.update(((a,b),(b,a)))

# Every covector is a conformal composition of cocircuits.
faces = {(0,0)}
stack = [(0,0)]
while stack:
    p,m = stack.pop()
    for a,b in cocircuits:
        if (p & b) or (m & a):
            continue
        f = (p | a, m | b)
        if f not in faces:
            faces.add(f)
            stack.append(f)
topes = sorted(p for p,m in faces if (p | m) == E)
tops = set(topes)
T = np.array(topes,dtype=np.int32)
print("central rank, cocircuits, covectors, topes:",
      rank,len(cocircuits),len(faces),len(topes))

def zeta(v):
    a = v.copy()
    for i in range(n):
        k = 1 << i
        w = a.reshape(-1,2*k)
        w[:,k:] += w[:,:k]
    return a

def zeros_below(p):
    return [k for k in range(E+1)
            if (p & (E^k), (E^p) & (E^k)) in faces]

stats = Counter()
byrank = Counter()
best = None
for p in topes:
    ks = zeros_below(p)
    signed = np.zeros(E+1,dtype=np.int32)
    facets = np.zeros_like(signed)
    for k in ks:
        signed[k] = (-1)**rk[k]
        facets[k] = int(rk[k] == 1)
    signed,facets = zeta(signed),zeta(facets)
    js = [k for k in ks if k]
    J = np.array(js,dtype=np.int32)[:,None]
    sep = (p ^ T)[None,:]

    # The coefficient of e_Q is a single formal monomial V(P,Q)
    # times the sum over face zero sets K contained in J \ Sep(P,Q).
    lhs = signed[J & (E ^ sep)]
    first = (J & sep) == 0
    last = (J & sep) == J
    if np.any(lhs != last):
        i,h = np.argwhere(lhs != last)[0]
        raise AssertionError(("row failure",p,js[i],topes[h],int(lhs[i,h])))
    # When RHS is present, b_J V(P',Q) has exactly the LHS exponent
    # vector: its two squarefree factors have disjoint support and union Sep.
    sep_prime = J ^ sep
    assert not np.any(last & (((sep_prime & J) != 0) | ((sep_prime | J) != sep)))
    stats["flags"] += len(js)
    stats["first"] += int(first.sum())
    stats["last"] += int(last.sum())
    stats["intermediate"] += int((~(first | last)).sum())

    for j in js:
        assert (p ^ j) in tops and (p ^ j) != p
        r = rk[j]
        byrank[r] += 1
        excess = int(facets[j]) - r
        if excess > 0:
            stats["nonsimplicial_flags"] += 1
            stats["proper_nonsimplicial_flags"] += int(j != E)
            score = (int(j != E),excess,r)
            if best is None or score > best[0]:
                best = (score,p,j)

print("flags by rank of J:",sorted(byrank.items()))
print("coefficient checks (base / intermediate / antipode):",
      stats["first"],stats["intermediate"],stats["last"])
print("total exact multivariate coefficients:",stats["flags"]*len(topes))
print("opposite pairs of row equations:",stats["flags"]//2)
print("nonsimplicial flags, including those with F nonzero:",
      stats["nonsimplicial_flags"],stats["proper_nonsimplicial_flags"])
assert best is not None

# Independently shell one nonsimplicial local chamber: find the first
# incident chamber of each face by searching a linear extension of the
# local tope poset, without using the alternating-sum formula.
_,p,j = best
pj = p & j
local = sorted({q & j for q in topes})
ks = [k for k in zeros_below(p) if (k & j) == k]
def word(pos,zero=0):
    return ''.join('0' if zero>>i&1 else '+' if pos>>i&1 else '-'
                   for i in range(n))

print("shelling witness P,F,J:",word(p),word(p,j),
      ''.join(labels[i] for i in range(n) if j>>i&1))
print("local rank, facets of P, local topes:",
      rk[j],sum(rk[k]==1 for k in ks),len(local))
examples = {}
for q in local:
    order = sorted(local,key=lambda a:((a^q).bit_count(),a))
    counts = [0]*(rk[j]+1)
    for k in ks:
        earliest = next(a for a in order if not ((a^pj) & (j^k)))
        assert earliest == ((pj & (j^k)) | (q & k))
        if earliest == pj:
            counts[rk[k]] += 1
    alt = sum((-1)**i * v for i,v in enumerate(counts))
    assert alt == int(q == (pj^j))
    category = "first" if q == pj else "last" if q == (pj^j) else "intermediate"
    if category not in examples or sum(counts) > sum(examples[category][1]):
        examples[category] = (word(q,E^j),counts,alt)
for category in ("first","intermediate","last"):
    print(category,"base, new-face counts by codimension, alternating sum:",
          examples[category])
```
