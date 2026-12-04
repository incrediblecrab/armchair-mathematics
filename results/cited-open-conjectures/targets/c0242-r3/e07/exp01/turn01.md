```python
from math import comb, isqrt
from collections import Counter, defaultdict

p = 4133
n = 2*p
for q in (p, 8263, 4129, 4127):
    assert all(q % d for d in range(2, isqrt(q)+1))

b = 1
for k in range(1, p):
    b = b*(n-k+1)//k
    assert b % p == 0 and ((-1)**k*(b//p)*k + 2) % p == 0
print("Verified divided binomial congruence at all", p-1, "paired indices.")

# L and R use distance from their respective endpoints. C starts at p-6.
# Pack eight signed rows into one integer. Every residual digit has absolute
# value <= 1024, so a zero packed residual implies eight separate zeros.
L, R, C = ([0]*13 for _ in range(3))
for j, ell in enumerate((4129, 4127)):
    r = 8263-2*ell
    assert 2**(r+1) < ell
    for t in range(4):
        for i in range(r+1):
            u = t+i
            coef = (-1)**(r-i)*comb(r,i) << (12*(4*j+t))
            L[u] += coef
            R[n-2*ell-u] += coef
            C[ell+u-(p-6)] += 2*coef

def sums(cols):
    out = [0]
    for v in cols:
        out += [s+v for s in out]
    return out

ls, rs, cs = map(sums, (L,R,C))
center = defaultdict(list)
for c in range(1 << 13):
    if not (c & (1 << 6)):
        center[cs[c]].append(c)
outer = [m for m in range(1 << 13) if not (m & 9)]
right = defaultdict(list)
for m in outer:
    right[m & 6].append((m,rs[m]))

hit = [0,0,0]
allbits = [(1<<13)-1]*3
counts = Counter()
centers = Counter()
boundaries = Counter()
survivors = []
for l in outer:
    key = ((l & 2) << 1) | ((l & 4) >> 1)
    for r, sr in right[key]:
        for c in center.get(ls[l]+sr, ()):
            for j,m in enumerate((l,r,c)):
                hit[j] |= m
                allbits[j] &= m
            centers[c] += 1
            boundaries[l & 6] += 1
            counts["joined"] += 1
            # At the center the reflection reverses this 13-bit word.
            local_pal = l == r and all(((c >> i) ^ (c >> (12-i))) & 1 == 0
                                        for i in range(6))
            counts["locally D=0" if local_pal else "locally D!=0"] += 1
            survivors.append((l,r,c))

print("Normalized projected join:", dict(counts))
print("Counts by (F(1),F(2)):",
      {(k>>1 & 1,k>>2 & 1):v for k,v in sorted(boundaries.items())})
print("Distinct center words:",len(centers))
for j,name in enumerate(("left distance","right distance","center offset from 4127")):
    print(name, "forced zero", [i for i in range(13) if not (hit[j]>>i & 1)],
          "forced one", [i for i in range(13) if allbits[j]>>i & 1])
print("Most frequent center words, in increasing-index order:",
      [(format(c,"013b")[::-1],v) for c,v in centers.most_common(12)])

# Exact first pass: extend each joined word by zero outside the three bands.
inds = list(range(13)) + list(range(p-6,p+7)) + list(range(n-12,n+1))
weights = {i: (-1)**i*comb(n,i) for i in inds}
restricted = Counter()
for l,r,c in survivors:
    supp = ([i for i in range(13) if l>>i & 1] +
            [n-i for i in range(13) if r>>i & 1] +
            [p-6+i for i in range(13) if c>>i & 1])
    if not supp:
        continue
    bal = sum(1 if i < p else -1 for i in supp)
    if bal:
        continue
    restricted["count balanced"] += 1
    if sum((1 if i < p else -1)*min(i,n-i)**2 for i in supp) % p:
        continue
    restricted["also quadratic D"] += 1
    if (sum(min(i,n-i) for i in supp) % p or
        sum(pow(min(i,n-i),-1,p) for i in supp) % p):
        continue
    restricted["all four divided constraints"] += 1
    moments = tuple(sum(weights[i]*i**j for i in supp) for j in range(4))
    if moments == (0,0,0,0):
        print("EXACT COUNTEREXAMPLE:", n, sorted(supp), moments)
        restricted["four exact zeros"] += 1
print("Nonconstant zero-extensions only:",dict(restricted))
```
