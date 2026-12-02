```python
from math import comb
from collections import defaultdict

# Mark h specified lines on a fixed support of size s: take the coefficient
# of their squarefree monomial when the individual line lengths are 2+y_i.
# B[s] counts flags ending at a single fixed transversal, by rank mask.
B = [{0: 1}]
for s in range(1, 7):
    row = defaultdict(int)
    for i in range(s):
        for mask, ct in B[i].items():
            row[mask | (1 << (s-1))] += comb(s, i)*ct
    B.append(row)

L = {(s,h): {mask: 2**(s-h)*ct for mask,ct in B[s].items()}
     for s in range(7) for h in range(s+1)}
W = {}
for s in range(1, 6):
    for h in range(s+1):
        row = defaultdict(int)
        # When the terminal flat is whole, no point choices are made on
        # newly added lines. Its predecessor must contain all marked lines.
        for i in range(h, s+1):
            m = comb(s-h, i-h)
            for prev in (L[i,h], W.get((i,h), {})):
                for mask, ct in prev.items():
                    row[mask | (1 << s)] += m*ct
        W[s,h] = row

# Theorem 4.9: stable missing ranks S in [5], flag-h at [6]\S.
weights = [[0]*4 for _ in range(64)]
for S in range(32):
    if S & (S << 1):
        continue
    D = 63 ^ S
    for mask in range(64):
        if not (mask & ~D):
            weights[mask][S.bit_count()] += (-1)**(D.bit_count()-mask.bit_count())

C = {}
for s,h in L:
    C[s,h] = tuple(sum(ct*weights[mask][k]
                       for row in (L[s,h], W.get((s,h), {}))
                       for mask,ct in row.items()) for k in range(4))

# There are binom(b,h) choices of marks, then binom(m-h,s-h) supports.
# Vandermonde expands the latter in binom(m-7,p), giving 28 fixed cubics.
V = {(h,p): tuple(sum(comb(7-h,s-h-p)*C[s,h][k] for s in range(h+p,7))
                  for k in range(4)) for h in range(7) for p in range(7-h)}

def gamma(a,b,n):
    return tuple(sum(comb(b,h)*(n-2)**h*comb(a+b-7,p)*v[k]
                     for (h,p),v in V.items()) for k in range(4))

for a,b,expected in [(6,1,(634,39135,169772,48048)),
                     (4,3,(1290,77994,333010,92976)),
                     (1,6,(3639,215305,903087,248303))]:
    assert gamma(a,b,3) == expected
print("Cross-checks agree with A^{-1}Z.")
print("V[0,0]:", V[0,0], "V[6,0]:", V[6,0])
for i,j in [(0,1),(-1,16),(-1,10),(-1,1),(-8,1)]:
    vals = [sum(c*i**k*j**(3-k) for k,c in enumerate(v)) for v in V.values()]
    print(f"{j}^3 V({i}/{j}) range:", min(vals),max(vals))
print("Leading coefficient range:", min(v[3] for v in V.values()),
      max(v[3] for v in V.values()))
```
